import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.NormComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CoveredModuleRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Rounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankFromBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.FreeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.KernelCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NearlyRegularComplexes

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {p u a : Deg H} {r R x θ η s : ℝ}

theorem exists_toCoh (E : Y.Sheaf H) : ∃ w : sp E.finite ⟶ coh 0 E.cx, ∀ a : Deg H, IsConvex a.1 → IsIso (w.app a) := by
  let u := (GrMod.mapCoefficientsFunctor _ (toQuot Y.Cᵐᵒᵖ)).map ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).inv.app E.M) ≫ (Rate.Roof.toRows (Y.all.axes H) _ 0).app _
  let w : sp E.finite ⟶ coh 0 E.cx := ⟨fun a => ObjectProperty.homMk (u.app a), fun a b x => ObjectProperty.hom_ext _ (u.comm a b x)⟩
  refine ⟨w, fun a c => ?_⟩
  have : IsIso ((isFinite _).ι.map (w.app a)) := IsIso.comp_isIso' ((GrMod.eval _ _ a ⋙ toQuot _).mapIso
    ((HomologicalComplex.homologyFunctorSingleIso _ (.up ℤ) 0).app E.M)).isIso_inv (Rate.Roof.isIso_toRows (E.regular _ c) 0)
  exact isIso_of_reflects_iso (w.app a) (isFinite _).ι

theorem len_eq_dim_of_hasRows {M : Y.Mod H} (f : FormsAsCovers.Rate.Fast.HasRows M) : len ((sp f).obj a) = dim M a := Rate.Fast.len_toSpaces ..

theorem rank_spMap {M N : Y.Mod H} (f : FormsAsCovers.Rate.Fast.HasRows M) (g : FormsAsCovers.Rate.Fast.HasRows N) (φ : M ⟶ N) :
    rank ((spMap f g φ).app a) = (Rk (φ.app a).hom.range ⊥).toReal := (Rate.Fast.rank_toSpaces ..).trans (congrArg _ ((Transport.Frame.erank_eq _).trans (Diagonal.gauge_eq_Rk ..)))

theorem rank_act {M : Y.Mod H} (f : FormsAsCovers.Rate.Fast.HasRows M) {b} (e : a + u = b) (s) : rank ((sp f).act a b (Y.all.of u s)) = Summit.Model.reach M a b s := by
  rw [RegularPairs.rank_act_eq_toReal_erank, Summit.Model.reach, ← e, add_sub_cancel_left, Transport.Frame.erank_eq, Diagonal.gauge_eq_Rk]

theorem isoError_act {M : Y.Mod H} (f : FormsAsCovers.Rate.Fast.HasRows M) {b} (e : a + u = b) (s) : isoError ((sp f).act a b (Y.all.of u s)) = Summit.Model.Over.loss M a (a + u) s := by
  subst e; rw [isoError_eq, len_eq_dim_of_hasRows, len_eq_dim_of_hasRows, rank_act f rfl, Summit.Model.Over.loss_eq (f _) (f _)]

variable (d) in
def rise : ℝ := (2 * (d + 3) + 1) ^ d

theorem rise_pos : 0 < rise d := by unfold rise; positivity

variable [NeZero d]

theorem gauge_free (pos : 0 < r) (cp : Cvx p) (cu : IsConvex u.1) (le : Cvx ((3 : ℝ) • p - u)) (m : x ∈ Set.Icc 0 1) :
    gauge p x ((Summit.Free.sheaf Y pos H).twist u cu).cx ≤ 2 * (d + 1) * rise d * (r * X.vol p) * x := by
  let Γ := Summit.Free.sheaf Y pos H
  obtain ⟨w, iso⟩ := exists_toCoh (Γ.twist u cu)
  have x0 := m.1; have v0 : 0 ≤ X.vol p := nonneg_of_mul_nonneg_right (Summit.Free.dim_module (Y := Y) (pos := pos) cp ▸ ENNReal.toReal_nonneg) pos
  have := rise_pos (d := d); have d0 := d.cast_nonneg (α := ℝ)
  have row (n : ℕ) : IsConvex (n • p).1 := nsmul_mem (S := (convex P).Convex) cp n
  have few {n} (l : n ∈ Finset.range (d + 1)) : Cvx ((d + 3 : ℝ) • p - (n • p + u)) := (le.add (cp.smul (sub_nonneg.2 (Nat.cast_le (α := ℝ) |>.2 (Finset.mem_range_succ_iff.1 l))))).congr
  have first : thinAt p x (Γ.twist u cu).cx ≤ (d + 1) * (r * (x * (rise d * X.vol p))) := Transport.Frame.thin_le_units (by positivity) fun s k unit =>
    (Finset.sum_le_card_nsmul _ _ (r * (x * (rise d * X.vol p))) fun n l => by
      have c : IsConvex (n • p + x • p).1 := Divisors.add_mem (row n) (cp.smul x0)
      have := iso _ (row n); have := iso _ c
      have e := congrArg RamanujanBound.rank (w.comm (n • p) (n • p + x • p) (Y.flat.all.of (x • p) s))
      rw [rank_comp_mono, rank_epi_comp] at e
      have thin := ((isoError_act Γ.finite (add_right_comm (n • p) u (x • p)) s).trans_le (Summit.Model.Over.loss_le_thin (Γ.finite _) (Γ.finite _) k unit)).trans
        (Summit.Free.thin_module (Divisors.add_mem (row n) cu) (cp.smul x0))
      grw [add_comm (x • p).1, ← Submodule.coe_add, Covers.vol_lipschitz X (a := n • p + u) (Divisors.add_mem (row n) cu) cp (few l) ⟨x0, by linarith [m.2]⟩, add_sub_cancel_left] at thin
      grw [Transport.Frame.lossAt_le_irreg, Products.Rough.irregularity_sheafComplex_eq_zero _ (row n), Products.Rough.irregularity_sheafComplex_eq_zero _ c, add_zero, add_zero, rise, ← thin, isoError_eq, isoError_eq,
        ← len_congr (asIso (w.app (n • p))), ← len_congr (asIso (w.app (n • p + x • p)))]
      first | exact le_of_eq (congrArg (_ - 2 * ·) e) | exact le_of_eq (congrArg (_ - 2 * ·) e.symm)).trans_eq (by simp)
  have second : size p (Γ.twist u cu).cx ≤ (d + 1) * (r * (rise d * X.vol p)) := (size_eq_sum ..).trans_le <| (Finset.sum_le_card_nsmul _ _ (r * (rise d * X.vol p)) fun n l => by
    have := iso _ (row n)
    rw [sub_eq_zero.1 (Products.Rough.irregularity_sheafComplex_eq_zero (Γ.twist u cu) (row n)), ← len_congr (asIso (w.app (n • p))), len_eq_dim_of_hasRows]
    refine (Summit.Free.dim_module (Y := Y) (pos := pos) (a := n • p + u) (Divisors.add_mem (row n) cu)).trans_le ?_
    grw [Covers.vol_le X (a := n • p + u) (Divisors.add_mem (row n) cu) (few l), Submodule.coe_smul, X.vol_smul cp (by positivity), rise]
    gcongr _ * (?_ ^ d * _); linarith).trans_eq (by simp)
  grw [Transport.gauge, first, second]; exact le_of_eq (by ring)

theorem exists_cover {M : Y.Mod H} (L : Flat fun _ => M) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) p) (cu : IsConvex u.1) (pos : 0 < r) (θ0 : 0 < θ) (steady : IsSteady M (-u))
    (thin : Kernels M (-u) (θ • p) η) (few : dim M (-u) ≤ s ∧ dim M (-u + θ • p) ≤ s) (slow : dim M (-u + θ • p) ≤ dim M (-u) + η) (many : s * s / θ ^ d ≤ r * X.vol p * η) :
    ∃ ψ : ((Summit.Free.sheaf Y pos H).twist u cu).M ⟶ spread L.mod, dim (spread L.mod) (-u + θ • p) ≤ (Rk (ψ.app (-u + θ • p)).hom.range ⊥).toReal + 3 * η := by
  have v0 := Covers.vol_pos big am
  obtain ⟨φ, le⟩ := Summit.Free.exists_large_hom (v := θ • p) L big steady (am.smul θ0).nef (Covers.vol_pos big (am.smul θ0)) pos thin
  obtain ⟨ψ, e⟩ := RegularPairs.exists_cover pos φ
  refine ⟨Covers.homOf ψ.val fun a b t m v => .trans (congrArg (ψ.val b) (Subtype.ext ?_)) (ψ.comm m v), ?_⟩
  · exact .trans (by rw [← Covers.mul_twist]; rfl) (Summit.Free.mul_module (pos := pos) (a := a + u) (b := b + u) (s := t) (by rwa [add_sub_add_right_eq_sub]) v)
  change _ ≤ (Rk (ψ.val _).range ⊥).toReal + _
  rw [e, neg_add_cancel_comm, Covers.dim_next]
  rw [Submodule.coe_smul, X.vol_smul (show IsConvex p.1 from am.nef) θ0.le] at le
  have : dim M (-u) * (dim M (-u + θ • p) / (r * (θ ^ d * X.vol p))) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact (mul_le_mul few.1 few.2 ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans few.1)).trans (((div_le_iff₀ (by positivity)).1 many).trans_eq (by ring))
  linarith only [le, this, slow]

def IsCovered (am : IsAmple (Y.all.rich H) p) {A S : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)} (f : A ⟶ S) (N : ℕ) (η : ℝ) (c : Deg H) : Prop :=
  ∀ n < N, Ranks.koszulHomologyLength₃ am.axes S (c + n • p) ≤ η ∧ len (S.obj (c + n • p)) ≤ rank (f.app (c + n • p)) + η

theorem len_le_rank_add_of_ample {A S : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)} (f : A ⟶ S) (am : IsAmple (Y.all.rich H) (u - a)) (first : len (S.obj a) ≤ rank (f.app a) + x)
    (flaw : Ranks.koszulHomologyLength₃ am.axes S (a - d • (u - a)) ≤ η) : len (S.obj u) ≤ rank (f.app u) + ((d + 1) * x + η) := by
  have e (a) : rank ((cokernel.π f).app a) = len (S.obj a) - rank (f.app a) := (rank_of_epi _).trans ((len_congr (PreservesCokernel.iso (GrMod.eval _ _ a) f)).trans (len_cokernel _))
  have := Ranks.rank_app_le_mul_add_koszulHomologyLength (𝔸 := am.axes) (c := a - d • (u - a)) (cokernel.π f)
  rw [e, e, am.axes_h, succ_nsmul, ← add_assoc, sub_add_cancel, add_sub_cancel] at this
  grw [flaw, sub_le_iff_le_add'.2 first] at this
  linarith only [this]

variable (d) in
set_option maxHeartbeats 1600000 in
theorem exists_rounding_deep_bound (K : ℕ) : ∃ N ≥ (1 : ℕ), ∃ C > (0 : ℝ), ∀ {P I : Type} [Divisors P] {X : Summit.Model P d} {l : Filter I} {H t D p a}, Deep X l (H := H) t D p a → 0 ≤ a →
    ∀ Λ ≥ 0, ∀ ε > 0, ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ (am : IsAmple (Y.all.rich (H i)) (p i)) (E : Y.Sheaf (H i)) ⦃S⦄ (f : sp E.finite ⟶ S), X.IsBig (H i) →
      AreSmall Y (D i) ((N : ℝ)⁻¹ • p i) → (∀ x ∈ Set.Icc 0 1, gauge (p i) x E.cx ≤ Λ * x) →
      (∀ g : Deg (H i), g.1 ∈ D i → ∀ n ∈ Finset.Icc 1 N, S.act (n • p i) (n • p i + g) (Y.all.of g 1) = 0) →
      ∃ (Q : Y.Cx (H i)) (Z : _) (u : Z ⟶ S) (v : Z ⟶ coh 0 Q), |value (t i) Q| ≤ C * a * size (p i) Q + ε ∧ (∀ x ∈ Set.Icc 0 1, gauge (p i) x Q ≤ 2 * N * Λ * x) ∧
        ∀ ⦃c η⦄, Cvx c → Cvx (K • p i - c) → IsCovered am f N η (p i) → IsCovered am f N η c → isoError (u.app c) + isoError (v.app c) + irreg Q c ≤ N * η := by
  obtain ⟨C₀, z, one, sum, all⟩ := Transport.Frame.exists_sharp d
  obtain ⟨o, two, round⟩ := Robustness.Exact.exists_quotient d C₀ K
  obtain ⟨N, N1, round, tiny⟩ := ((eventually_ge_atTop 1).and (round.and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const
    (show 0 < Transport.Frame.tiny d C₀ by unfold Transport.Frame.tiny; positivity)))).exists
  obtain ⟨C, C0, bound⟩ := Values.exists_bound one sum all o 0
  refine ⟨N, N1, C, C0, fun {P I _ X l H t D p a} deep a0 Λ Λ0 ε ε0 => mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  refine (bound (𝒰 := 𝒰) (η := fun _ x => 2 * N * Λ * x) (fun _ lim e pos => let ⟨_, _, b, θ, w, sum, k⟩ := deep lim e pos; ⟨_, _, b, θ, w, sum, le k⟩) a0
    ⟨fun _ _ m => mul_nonneg (by positivity) m.1, fun _ e => ((((continuous_const_mul (2 * N * Λ)).tendsto' 0 0 (mul_zero _)).eventually_le_const e).filter_mono
      nhdsWithin_le_nhds).mono fun _ l => .of_forall fun _ => l⟩ ε0).mono fun i bound Y am E S f big small linear kills => ?_
  obtain ⟨⟨σ, sharp⟩, w, iso⟩ := And.intro (all ⟨Y.all.rich (H i), ⟨Y.Cᵐᵒᵖ⟩⟩ (p i) am) (exists_toCoh E)
  have left {c : Deg (H i)} (x : Cvx c) : IsIso ((pushout.inl f w).app c) := ((IsPushout.of_hasPushout f w).map (GrMod.eval _ _ c)).isIso_inl_of_isIso (inst := iso c x)
  have row (n : ℕ) : Cvx (n • p i) := nsmul_mem am.nef n
  obtain ⟨Q, g, ⟨k, ⟨A, ext, low⟩, band⟩, near⟩ := round (Values.own am (Values.kind Y (H i) (D i))) sharp (Values.small_kind small) am.axes rfl (pushout.inr f w)
    ⟨tendsto_of_linear linear, nofun, nofun⟩ (fun c m => Products.Rough.irregularity_sheafComplex_eq_zero E (sub_add_cancel c (p i) ▸ add_mem m.1 am.nef : c ∈ (Y.all.rich (H i)).nef))
    fun n m => ⟨nofun, fun y ⟨k, e⟩ => by
      have := left (row n)
      have z : S.act (n • p i) (n • p i + y.g) y.x = 0 := (congrArg _ (congrArg Subtype.val e)).trans (kills _ k n m)
      exact (_ ≫= zero_of_epi_comp ((pushout.inl f w).app (n • p i)) ((GrMod.Hom.comm ..).symm.trans ((z =≫ _).trans zero_comp))).trans comp_zero⟩
  have slow (x) (m : x ∈ Set.Icc (0 : ℝ) 1) : gauge (p i) x Q ≤ 2 * N * Λ * x :=
    (Ranks.Kind.gauge_below (κ := Values.kind Y (H i) (D i)) m am.nef k.below).trans ((mul_le_mul_of_nonneg_left (linear x m) (by positivity)).trans_eq (mul_assoc ..).symm)
  obtain ⟨Z, v, u, same⟩ := Covers.exists_span_comp (image.ι (biprod.lift (pushout.inr f w) (Ranks.cohMap g)) ≫ biprod.snd) (image.ι _ ≫ biprod.fst) (pushout.inl f w) (𝟙 S)
  refine ⟨Q, Z, u, v, ?_, slow, fun c η cc lc x y => ?_⟩
  · refine le_of_eq_of_le (congrArg (|t i ·|) (funext fun _ => by simp [Large.chi])) (bound big sharp (Values.small_of_le small am.nef tiny) (IsExt.zero_id (isZero_zero _) Q)
      (List.forall_mem_cons.2 ⟨⟨.zero (isZero_zero _), (Values.isClass sharp (o • p i)).zero⟩, List.forall_mem_singleton.2
        ⟨k.has, Values.isProbe_of_isFine_of_isPart sharp (Products.Rough.isFine_twist_of_two_le am E nofun two) ⟨.quot .base ext low.2, band⟩⟩⟩) slow)
  have key {c} (cc : Cvx c) (h : IsCovered am f N η c) : IsCovered am (pushout.inr f w) N η c := fun n l => by
    have cc := cc.add (row n)
    have := left cc; have := iso _ cc
    have e := congrArg (fun u : sp E.finite ⟶ pushout f w => RamanujanBound.rank (u.app (c + n • p i))) (pushout.condition (f := f) (g := w))
    simp only [GrMod.comp_app] at e
    rw [rank_comp_mono, rank_epi_comp] at e
    rw [← e, ← len_congr (asIso ((pushout.inl f w).app (c + n • p i)))]
    exact ⟨(Ranks.defect_le_add_of_isoError_le (η := 0) (pushout.inl f w) fun k _ => have := left (c := c + n • p i + k • am.axes.h) (cc.add (row k))
      (isoError_of_isIso _).le).2.trans (by simpa using (h n l).1), (h n l).2⟩
  rw [add_comm (isoError (u.app c)), same c (left cc) (IsIso.id _), add_comm (isoError _)]
  exact near c cc lc (Products.Rough.irregularity_sheafComplex_eq_zero E cc) η fun n l => List.forall_mem_cons.2 ⟨(succ_nsmul' (p i) n).symm ▸ key am.nef x n l, List.forall_mem_singleton.2 (key cc y n l)⟩

omit [NeZero d] in
theorem size_of_rows {Q : Y.Cx H} (nef : IsConvex p.1) (h : ∀ n ∈ Finset.Icc 1 (d + 1), len ((coh 0 Q).obj (n • p)) + irreg Q (n • p) ≤ x) : size p Q ≤ cost d 1 * (d + 1) * x :=
  Tame.size_le_rows (A := Y.all.rich H) (a := p) nef ((one_smul ℝ p).symm ▸ .refl nef) fun n l => succ_nsmul p n ▸ h (n + 1) (by simpa)

end FormsAsCovers.Summit.Far.Spare
