import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.ReadingDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.AlmostSolutions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.TestVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Multilinear
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.HeckeOperator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.GelfandTrick
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Projection
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}

theorem proPClassGroup_kernelTranslate (s g) : IsContinuousLinear p (kernelTranslate (𝒱 := 𝒱) X s g) := by
  refine .pi fun τ => .pi fun a => .pi fun a' => ?_
  cases s
  · exact IsContinuousLinear.comp ⟨(LinearMap.mulLeft ℂ_[p] (X.rep 𝒱 g⁻¹)).isLinear, continuous_const_mul _⟩ (((IsContinuousLinear.id.app τ).app a).app _)
  · exact IsContinuousLinear.comp ⟨(LinearMap.mulRight ℂ_[p] (X.rep 𝒱 g⁻¹)).isLinear, continuous_mul_const _⟩ (((IsContinuousLinear.id.app τ).app _).app a')

theorem cl_cap (f : Chain K N) (η) : IsContinuousLinear p fun k : Kern K 𝒦 𝒱 => cap f k η := by
  refine .pi fun s => .pi fun a => ?_
  obtain ⟨n, m, s', t, a', -, h⟩ := exists_cap_eq f s
  simp only [h]
  exact .sum (fun i => .zsmul (.pi fun y => .sum (fun x => IsContinuousLinear.smul (f := fun k : Kern K 𝒦 𝒱 => k (t i) a (a' i) x y)
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, Continuous.matrix_elem (by fun_prop) x y⟩ _) _) _) _

theorem IsContinuousLinear.cob {E E' I : Type} [AddCommGroup E] [Module ℂ_[p] E] [TopologicalSpace E] [AddCommGroup E'] [Module ℂ_[p] E'] [TopologicalSpace E']
    [IsTopologicalAddGroup E'] {f : E → List I → E'} (h : ∀ s, IsContinuousLinear p (f · s)) (s) : IsContinuousLinear p fun x => Z.K.cob (f x) s := by
  induction s generalizing f with
  | nil => exact .zero
  | cons x s ih => exact (h s).sub (ih fun _ => h _)

theorem isMove_kernelTranslate (v : P) : IsMove fun s g => kernelTranslate (𝒱 := 𝒱) X s (atP X v g) :=
  ⟨fun _ _ => (proPClassGroup_kernelTranslate _ _).1, fun s y g k => by cases s <;> simp only [kernelTranslate, onSide, map_mul, _root_.mul_inv_rev, mul_assoc],
    fun _ _ _ => by simp only [kernelTranslate, mul_assoc]⟩

theorem isMove_move {v : P} (δ : (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) : IsMove (move (F := F v) (𝒱 := 𝒱) δ) := by
  have this (g h) : IsLinearMap ℂ_[p] (tr (F := F v) (𝒱 := 𝒱) δ g h) :=
    ⟨fun _ _ => funext₂ fun _ _ => by simp only [tr, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib],
      fun c _ => funext₂ fun _ _ => by simp only [tr, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm c]⟩
  exact ⟨fun s _ => by cases s <;> apply this, fun _ _ _ _ => move_onSide .., fun _ _ _ => by simp only [move, tr_tr, mul_one, one_mul]⟩

theorem Fits.std_of_le {Λ} (h : Fits X 𝒱 hU ϰ S Λ) {T} (le : S ⊆ T) : (X.level 𝒱 hU ϰ).IsStd p T ϰ := by
  refine { h.std with full := fun a ha => ?_ }
  obtain ⟨u, e, -⟩ := h.std.full a ha
  obtain ⟨u', e', k⟩ := h.std.full _ (h.std.le _ (h.std.prod (tame p K \ T) _ u.2))
  refine ⟨u', ?_, k⟩
  rw [e', e, AdelicRules.part_part, AdelicRules.part_part]
  congr 2; ext w; have := @le w; simp; tauto

variable (X S) in
structure Trial where
  ρ : ℝ
  bad : Finset (RamanujanSelberg.Pl K)
  A : Op.Aux p K
  le : S ⊆ A.S
  avoid : ∀ w ∈ bad, w ∈ A.S → w ∈ S
  δ : ∀ v, (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ
  norm_δ : ∀ v u, ‖(δ v u : ℂ_[p])‖ = 1
  f : (FiniteAdeles₈ K)ˣ → ℂ_[p]
  isFun : IsFun p A.S f
  near : ∀ y v u, ‖f (y * X.inc v u) - δ v u * f y‖ ≤ ρ

variable {J : Type} {l : Filter J} {T : J → Trial X S} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N} {t : J → ∀ v, EndValuedBanachSpace (F v) 𝒱}

theorem bdd_move {v} {α : J → EndValuedBanachSpace (F v) 𝒱} (h : ∃ C, ∀ j, ‖α j‖ ≤ C) (s g) : ∃ C, ∀ j, ‖move ((T j).δ v) s g (α j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h
  suffices ∀ g h, ∃ C, ∀ j, ‖tr ((T j).δ v) g h (α j)‖ ≤ C by cases s <;> apply this
  intro g h
  have e (j g x y) : ‖𝒱.loc ((T j).δ v) g x y‖ = ‖𝒱.loc (1 : (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) g x y‖ := by
    simp [Weight.loc, Weight.twist, (T j).norm_δ]
  obtain ⟨D, hD⟩ := Finite.exists_le fun x : _ × _ =>
    ∑ a, ∑ b, ‖𝒱.loc (1 : (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) h x.1 a‖ * ‖𝒱.loc (1 : (𝒦 v)ˣ →ₜ* ℂ_[p]ˣ) g b x.2‖ * C
  refine ⟨|D|, fun j => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun x => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y =>
    le_trans (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => ?_) ((hD (x, y)).trans (le_abs_self _))⟩
  rw [norm_smul, norm_mul, e, e]; gcongr
  exact (𝔰.𝔈.norm_pull ((F v).isUnit_mulMat g h) _).trans_le ((norm_le_pi_norm _ b).trans ((norm_le_pi_norm _ a).trans (hC j)))

theorem bdd_update (h : ∀ w, ∃ C, ∀ j, ‖t j w‖ ≤ C) {v} {α : J → EndValuedBanachSpace (F v) 𝒱} (k : ∃ C, ∀ j, ‖α j‖ ≤ C) (w) :
    ∃ C, ∀ j, ‖Function.update (t j) v (α j) w‖ ≤ C := by
  obtain rfl | e := eq_or_ne w v
  · simpa
  · simpa [e] using h w

section
variable (fit : Fits X 𝒱 hU ϰ S Λ) (hρ : Tendsto (fun j => (T j).ρ) l (𝓝 0)) (bd : ∀ w, ∃ C, ∀ j, ‖t j w‖ ≤ C) {k : Kern K 𝒦 𝒱}
include fit

theorem Solves.isZeta (h : Solves p l (fun j => kerOf ϰ Z (T j).A (T j).f (t j)) k) (hb : Tendsto (fun j => (T j).bad) l atTop) : IsZeta X ϰ S k := by
  have z (j) := isZeta_kerOf Z (fit.std_of_le (T j).le) (T j).isFun (t j)
  have ev (τ a a') : IsContinuousLinear p fun k : Kern K 𝒦 𝒱 => k τ a a' := ((IsContinuousLinear.id.app τ).app a).app a'
  refine ⟨fun τ e => h.eq' (IsContinuousLinear.id.app τ) .zero (.of_forall fun j => (z j).deg τ e), fun τ e => h.eq' (IsContinuousLinear.id.app τ) .zero (.of_forall fun j => (z j).rel τ e),
    fun γ τ a a' => h.eq' (ev _ _ _) (ev _ _ _) (.of_forall fun j => (z j).left ..),
    h.eq' (f := cob) (.pi (IsContinuousLinear.cob IsContinuousLinear.id.app)) .zero (.of_forall fun j => (z j).closed),
    fun s u e => h.eq' (proPClassGroup_kernelTranslate _ _) (IsContinuousLinear.id.smul _) (.of_forall fun j => (z j).right s u e), fun w hw y τ a a' => ?_⟩
  have fin := StandardTests.finite_orb (w := w) (N := N)
  have := (hb.eventually_ge_atTop {w}).mono fun j e => (z j).sph w ⟨hw.1, mt ((T j).avoid w (by simpa using e)) hw.2⟩ y τ a a'
  simp only [finsum_mem_eq_finite_toFinset_sum _ (fin _)] at this ⊢
  exact h.eq' (.sum (fun _ => ev _ _ _) _) (.sum (fun _ => ev _ _ _) _) this

include hρ bd

variable (Z) in
theorem tendsto_kerOf_move (v s g) : Tendsto (fun j => kerOf ϰ Z (T j).A (T j).f (Function.update (t j) v (move ((T j).δ v) s g (t j v))) -
    kernelTranslate X s (atP X v g) (kerOf ϰ Z (T j).A (T j).f (t j))) l (𝓝 0) := by
  have std (j) := fit.std_of_le (T j).le
  choose C hC using bd
  simp only [fun j => kerOf_move Z (std j) (T j).isFun.ray (t j) ((T j).δ v)]
  refine (proPClassGroup_kernelTranslate _ _).tendsto (tendsto_pi_nhds.2 fun τ => tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun a' => tendsto_pi_nhds.2 fun x =>
    tendsto_pi_nhds.2 fun y => squeeze_zero_norm (fun j => ?_) (mul_zero (∏ w, C w) ▸ hρ.const_mul (∏ w, C w)))
  obtain ⟨M, hM⟩ := exists_multilinear_kerOf Z (std j)
  have r := (T j).isFun.ray
  have r' : IsRay (T j).A.S fun y => ((T j).δ v g.det : ℂ_[p])⁻¹ * (T j).f (y * X.inc v g.det) :=
    r.mono fun u h y => by dsimp only; rw [mul_right_comm y, h]
  have r'' : IsRay (T j).A.S ((fun y => ((T j).δ v g.det : ℂ_[p])⁻¹ * (T j).f (y * X.inc v g.det)) - (T j).f) :=
    (r'.and r).mono fun _ h y => congr_arg₂ (· - ·) (h.1 y) (h.2 y)
  rw [← hM _ _ r, ← hM _ _ r', ← map_sub, hM _ _ r'']
  refine (norm_kerOf Z (std j) r'' (r := (T j).ρ) (fun y => le_trans (le_of_eq ?_) ((T j).near y v g.det)) ..).trans ?_
  · rw [← one_mul ‖_‖, ← (T j).norm_δ v g.det, ← norm_mul]; simp [mul_sub]
  · have := (norm_nonneg _).trans ((T j).near 1 v 1)
    gcongr; apply hC

theorem Solves.line (h : Solves p l (fun j => kerOf ϰ Z (T j).A (T j).f (t j)) k) {w} (has : ∀ j, (Λ w).Has ((T j).δ w) (t j w)) (s) (g : (Λ w).J) :
    kernelTranslate X s (atP X w g) k = ((Λ w).ϰ g : ℂ_[p]) • k := by
  refine (h.eq (IsContinuousLinear.id.smul _) (proPClassGroup_kernelTranslate _ _) ((tendsto_kerOf_move Z fit hρ bd w s g).congr fun j => ?_)).symm
  obtain ⟨M, hM⟩ := exists_multilinear_kerOf Z (fit.std_of_le (T j).le)
  rw [has j, ← hM _ _ (T j).isFun.ray, M.map_update_smul, Function.update_eq_self, LinearMap.smul_apply, hM _ _ (T j).isFun.ray]

end

variable {r : Reader K 𝒦 𝒱} {π : ArtinSoluble.Z.Form} {C : ℝ} {v : P} {ω : GL (Fin N) (𝒦 v) → ℂ_[p]} {n : ℕ}

theorem Reader.Reads.tendsto (h : r.Reads Z S Λ π C) (sph : HasSph X 𝒱 π (Λ v) ω) (hρ : Tendsto (fun j => (T j).ρ) l (𝓝 0))
    (hb : Tendsto (fun j => (T j).bad) l atTop) (bd : ∀ w, ∃ C, ∀ j, ‖t j w‖ ≤ C) (has : ∀ j w, (Λ w).Has ((T j).δ w) (t j w))
    {α : J → EndValuedBanachSpace (F v) 𝒱} {D} (bα : ∀ j, ‖α j‖ ≤ D) (lev : ∀ j, Level ((T j).δ v) n (α j)) {s} (x) (hx : Rel s ω x) :
    Tendsto (fun j => comb x fun g => r.read (kerOf r.ϰ Z (T j).A (T j).f
      (Function.update (t j) v ((Λ v).proj ((T j).δ v) (move ((T j).δ v) s g (α j)))))) l (𝓝 0) := by
  obtain ⟨η, z, hη, -, cyc, eq⟩ := h.eq
  have this (j) : ∃ κ : EndValuedBanachSpace (F v) 𝒱 →ₗ[ℂ_[p]] Kern K 𝒦 𝒱, ∀ α, κ α = kerOf r.ϰ Z (T j).A (T j).f (Function.update (t j) v α) :=
    (exists_multilinear_kerOf Z (h.fits.std_of_le (T j).le)).elim fun M hM => ⟨(M.toLinearMap (t j) v).flip (T j).f, fun _ => hM _ _ (T j).isFun.ray⟩
  choose κ hκ using this
  have cl := (IsContinuousLinear.of z).comp (cl_cap (Z.fund r.U) η)
  have a := (Λ v).tendsto_comb (l := l) (s := s) (fun j => isMove_move ((T j).δ v)) (isMove_kernelTranslate (X := X) v) (fun _ _ => proPClassGroup_kernelTranslate _ _) κ
    (fun α C hC s g => ⟨bdd_move ⟨C, hC⟩ s g, by
      simpa only [hκ, Function.update_idem, Function.update_self] using tendsto_kerOf_move Z h.fits hρ (bdd_update bd ⟨C, hC⟩) v s g⟩) bα lev cl x fun k hk lv => by
      simp only [hκ] at hk
      simpa only [comb, map_finsuppSum, map_smul, kernelLineProj] using cyc _ ((hk.isZeta h.fits hb).exact h.fits Z.isFund
        (fun w ne => hk.line h.fits hρ (bdd_update bd ⟨D, bα⟩) fun j => by simpa [ne] using has j w) lv sph hη hx)
  have b (g) := ((IsContinuousLinear.of r.read).sub cl).tendsto_of_solves (l := l) (k := fun j => κ j ((Λ v).proj ((T j).δ v) (move ((T j).δ v) s g (α j)))) fun k hk => by
    simp only [hκ] at hk
    refine sub_eq_zero.2 (eq k S h.fits.finite (hk.isZeta h.fits hb)
      (fun e he => hk.eq' (.of e) .zero (.of_forall fun j => he _ _ _ (T j).le (T j).isFun)) fun w => hk.line h.fits hρ (bdd_update bd ?_) fun j => ?_)
    · obtain ⟨m, hm⟩ := (Λ v).exists_comb_proj n g
      have sum {α : GL (Fin N) (𝒦 v) → J → EndValuedBanachSpace (F v) 𝒱} (h : ∀ g, ∃ C, ∀ j, ‖α g j‖ ≤ C) : ∃ C, ∀ j, ‖comb m (α · j)‖ ≤ C := by
        choose C hC using h
        exact ⟨∑ g ∈ m.support, ‖m g‖ * C g, fun j => norm_sum_le_of_le _ fun g _ => (norm_smul_le _ _).trans (by gcongr; apply hC)⟩
      simp only [Line.proj, fun j => hm _ _ (isMove_move _) _ (lev j)]
      exact sum (bdd_move (sum (bdd_move (bdd_move ⟨D, bα⟩ s g) false)) true)
    · obtain rfl | ne := eq_or_ne w v
      · rw [Function.update_self]; exact NewVectorScalars.has_proj _ (NewVectorScalars.move_mem ⟨n, lev j⟩ s g)
      · simpa [ne] using has j w
  simpa only [comb, Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Line.proj, sub_add_cancel, hκ, smul_zero, Finset.sum_const_zero, add_zero] using
    (tendsto_finsetSum x.support fun g _ => (b g).const_smul (x g)).add a

theorem Reader.Reads.eventually (h : r.Reads Z S Λ π C) (sph : HasSph X 𝒱 π (Λ v) ω) {s c} (hω : Inv (!s) c ω) (n : ℕ) :
    ∀ᶠ e : ℝ × Finset (RamanujanSelberg.Pl K) in 𝓝 0 ×ˢ atTop, ∀ T : Trial X S, (T.ρ, T.bad) = e →
      ∀ t : ∀ v, EndValuedBanachSpace (F v) 𝒱, (∀ v, (Λ v).Has (T.δ v) (t v) ∧ ‖t v‖ ≤ n) → ∀ α : EndValuedBanachSpace (F v) 𝒱, Level (T.δ v) n α → ‖α‖ ≤ n →
      ∀ x, Rel s ω x → (∀ g ∈ x.support, ‖x g‖ ≤ n ∧ ∀ i j, ‖g i j‖ ≤ n ∧ ‖g⁻¹ i j‖ ≤ n) →
      ‖comb x fun g => r.read (kerOf r.ϰ Z T.A T.f (Function.update t v ((Λ v).proj (T.δ v) (move (T.δ v) s g α))))‖ ≤ 1 / (n + 1) := by
  let J := {j : Trial X S × (∀ v, EndValuedBanachSpace (F v) 𝒱) × EndValuedBanachSpace (F v) 𝒱 //
    (∀ v, (Λ v).Has (j.1.δ v) (j.2.1 v) ∧ ‖j.2.1 v‖ ≤ n) ∧ Level (j.1.δ v) n j.2.2 ∧ ‖j.2.2‖ ≤ n}
  have t := tendsto_comap (f := fun j : J => (j.1.1.ρ, j.1.1.bad)) (x := 𝓝 0 ×ˢ atTop)
  have := eventually_comb_le (fun j : J => j.2.2.1.inv s fun β => r.read (kerOf r.ϰ Z j.1.1.A j.1.1.f (Function.update j.1.2.1 v ((Λ v).proj (j.1.1.δ v) β)))) hω
    (h.tendsto (T := fun j : J => j.1.1) (t := fun j => j.1.2.1) sph t.fst t.snd (fun w => ⟨n, fun j => (j.2.1 w).2⟩) (fun j w => (j.2.1 w).1)
      (fun j => j.2.2.2) fun j => j.2.2.1) n n.one_div_pos_of_nat
  exact (eventually_comap.1 this).mono fun _ h T e t ht α a b => h ⟨(T, t, α), ht, a, b⟩ e

end ArtinSoluble.L.Multivectors
