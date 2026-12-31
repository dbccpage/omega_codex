import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorMapFactor
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.GroupRingFactorisation
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  {G α β I : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E} (hS : S.IsUniv)
  {F : Model 𝔈 K} {𝒱 : Weight N} {f : GL (Fin N) K → ℂ_[p]} [Fintype I] (B : Base F 𝒱)

theorem scalePole_surj (l) : Surjective (scalePole (p := p) (ι := α) l) := fun a => ⟨scalePole (-l) a, by
  have : ppow p l * ppow p (-l) = 1 := Subtype.ext (by simp [ppow, zpow_ne_zero, hp.out.ne_zero])
  simp only [scalePole, ← mul_assoc, this, one_mul]⟩

theorem boundaryVector_smul {s χ} (pos : F.PosOn s 𝒱 χ) {Φ} (h : IsCc Φ) (c : ℂ_[p]) : tf F 𝒱 s χ (fun k => c • Φ k) = c • tf F 𝒱 s χ Φ := by
  simp only [tf, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => TwoAux.tM_smul_of_isCc pos (TwoAux.cc_map h (· v u) rfl) _ u v

theorem Base.rep (h7 : 7 ≤ p) (s) {f : I → GL (Fin N) K → ℂ_[p]} (h : ∀ i, IsCoef 𝒱 (f i)) :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (v : Fin n → Pt K → _ → ℂ_[p]), (∀ j, v j ∈ overconvergentVectors hS F 𝒱 (Pole p (F.Idx N) × Pole p (F.Idx N))) ∧
      ∀ i x a, B.nb s (f i) x a = ∑ j, f i (g j) * v j x a :=
  let ⟨n, g, _, c, e⟩ := exists_interpolation 𝒱 h
  ⟨n, g, _, fun j => B.nb_comp_mem_ov hS h7 (c j) (fun _ => mem_unramifiedIntegers_iff.2 ⟨_, rfl⟩) s injective_id, fun i _ => B.baseVector_sum (e i)⟩

theorem exists_isOver_va_eq_mul_of_mem_ov {v} (h : v ∈ overconvergentVectors hS F 𝒱 α) (a) {c} (hc : c ∈ W2 p) : ∃ r, Bdry.IsOver r ∧ ∀ᶠ x in pf F 𝒱, va 𝔈 hS r x.χ = c * v x a := by
  obtain ⟨r, hr, e⟩ := exists_isOver_va_eq_const (𝔈 := 𝔈) hS hc
  obtain ⟨A, ⟨_, ⟨_, o⟩, -⟩, k⟩ := value_mul_mem_overconvergent h hr
  exact ⟨_, (o a).isOver, (k.and (e.filter_mono positiveFilter_le_far)).mono fun _ h => h.2 ▸ h.1 a⟩

theorem Base.baseVector_mem_family (h7 : 7 ≤ p) {ϰ : I → Ch p} (fin : ∀ i, IsOfFinOrder (ϰ i)) (s a) :
    (fun i x => B.nb s (coef 𝒱 (B.g (ϰ i))) x a) ∈ fam hS F 𝒱 ϰ := by
  obtain ⟨n, g, v, m, e⟩ := B.rep hS h7 s fun i => (B.eig_g (fin i)).isCoef
  choose r o k using fun j => exists_isOver_va_eq_mul_of_mem_ov hS (m j) a (B.g₀_mem (g j))
  exact fam_congr (sum_mem (t := .univ) fun j _ => mul_mem (character_mem_family (B.pr (g j))⁻¹) (value_mem_family_of_isOver (o j))) fun i =>
    (eventually_all.2 k).mono fun x k => by simp only [e, Finset.sum_apply, Pi.mul_apply, k, B.coef_g, mul_assoc]

structure Sc where
  h7 : 7 ≤ p
  a : Ch p → Pole p (F.Idx N) × Pole p (F.Idx N)
  m : Ch p → Ch p → (Kˣ →ₜ* ℂ_[p]ˣ) → ℂ_[p]
  meas : ∀ ϰ, Meas 𝔈 hS (m ϰ)
  inv : ∀ ϰ, IsOfFinOrder ϰ → ∀ᶠ x in pf F 𝒱, B.nb true (coef 𝒱 (B.g ϰ)) x (a (tame ϰ)) * m ϰ ϰ x.χ = 1

theorem nonempty_pole : Nonempty (Pole p α) := ⟨fun _ => 1, fun _ => one_pos⟩

theorem nonempty_sc (h7 : 7 ≤ p) : Nonempty (Sc hS B) := by
  have := nonempty_pole (p := p) (α := F.Idx N)
  have : ∀ τ ∈ Set.range tame, ∃ a r, Bdry.IsOver r ∧ IsUnit r ∧ ∀ᶠ x in pf F 𝒱, va 𝔈 hS r x.χ = B.nb true (coef 𝒱 (B.g τ)) x a := by
    rintro _ ⟨ϰ, rfl⟩
    obtain ⟨k, m, e⟩ := B.one
    refine B.exists_isUnit_va_eq_nb hS h7 (B.eig_g (tame_fin ϰ)).isCoef (fun k => by rw [B.coef_g]; exact mul_mem (tame_mem _ _) (B.g₀_mem _)) _ (k := k) ?_
    rw [B.coef_g, Base.g₀, Set.indicator_of_mem m, e, mul_one]
    exact norm_unit (tame_mem _ _) (tame_mem ϰ (B.pr k)) (by simp)
  choose! a ha using this
  suffices ∀ ϰ, ∃ m, Meas 𝔈 hS m ∧ (IsOfFinOrder ϰ → ∀ᶠ x in pf F 𝒱, B.nb true (coef 𝒱 (B.g ϰ)) x (a (tame ϰ)) * m ϰ x.χ = 1) by
    choose m h k using this; exact ⟨h7, a, m, h, k⟩
  intro ϰ
  by_cases fin : IsOfFinOrder ϰ; swap; · exact ⟨_, .ch 1, (absurd · fin)⟩
  obtain ⟨r, hr, u, er⟩ := ha _ ⟨ϰ, rfl⟩
  obtain ⟨n, g, v, m, e⟩ := B.rep hS h7 true fun b => (B.eig_g (ϰ := cond b ϰ (tame ϰ)) (by cases b; exacts [tame_fin ϰ, fin])).isCoef
  choose μ o k using fun j => exists_isOver_va_eq_mul_of_mem_ov hS (m j) (a (tame ϰ)) (mul_mem (tame_mem ϰ (B.pr (g j))⁻¹) (B.g₀_mem (g j)))
  refine (exists_meas_inv (hS := hS) (F := F) (𝒱 := 𝒱) fin hr u o fun j => (B.pr (g j))⁻¹).imp fun m => And.imp_right fun h _ => ?_
  filter_upwards [h, er, eventually_all.2 k] with x h er k
  simp only [Bool.forall_bool, cond_true, cond_false] at e
  refine .trans (congrArg (· * m ϰ x.χ) ?_) h
  rw [er, e.1, e.2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [k, B.coef_g, map_inv, Units.val_inv_eq_inv_val]
  have := (tame ϰ (B.pr (g j))).ne_zero
  generalize (ϰ (B.pr (g j))).1⁻¹ = c
  field_simp; ring

namespace Sc
variable {hS B} (D : Sc hS B)

def ν (s : Bool) (ϰ : Ch p) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : ℂ_[p] := cond s 1 (D.m ϰ ϰ χ)
def u : Scalars K := fun s ϰ n χ => tv F 𝒱 s (B.g ϰ) n (condSwap s (D.a (tame ϰ))).1 χ * D.ν s ϰ χ

section
variable {ϰ : Ch p} {Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]} (fin : IsOfFinOrder ϰ)

theorem factor (h : Eig F 𝒱 ϰ Φ) (s) : ∀ᶠ x in pf F 𝒱, ∀ a,
    tv F 𝒱 s Φ x.n a x.χ = D.u s ϰ x.n x.χ * (D.ν (!s) ϰ x.χ * B.nb s (coef 𝒱 Φ) x (a, (condSwap s (D.a (tame ϰ))).2)) := by
  filter_upwards [D.inv ϰ h.fin, eventually_pos_positiveFilter] with x e hx a
  rw [← mul_one (tv ..), ← e, B.nb_coef_eq_of_eig h hx, B.nb_coef_eq_of_eig (B.eig_g h.fin) hx]
  cases s <;> simp only [u, ν, condSwap, cond_true, cond_false, Bool.not_true, Bool.not_false, Prod.swap] <;> ring

theorem cont_ν (s s' ϰ) : ∀ᶠ x in far 𝔈 K, Cont s (D.ν s' ϰ) x.χ := by
  cases s'; exacts [(D.meas ϰ).cont s ϰ, .of_forall fun _ => tendsto_const_nhds]

include fin

theorem cont_u (s) : ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → Cont s (D.u s ϰ x.n) x.χ :=
  (D.cont_ν s s ϰ).mono fun _ h k => ((B.eig_g fin).cont k _ _).mul h

theorem u_ne (s) : ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → D.u s ϰ x.n x.χ ≠ 0 := by
  have key {Φ} (h : Eig F 𝒱 ϰ Φ) : ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → D.u s ϰ x.n x.χ = 0 → ∀ a, tv F 𝒱 s Φ x.n a x.χ = 0 := by
    obtain ⟨n, g, v, m, e⟩ := B.rep hS D.h7 s fun _ : Unit => h.isCoef
    choose A hA k using m
    filter_upwards [pos_dense s ((D.factor h s).and (eventually_all.2 k)), D.cont_u fin s, D.cont_ν s (!s) ϰ,
      eventually_all.2 fun j => cont_null hS s (hA j)] with x d c1 c2 c3 pos z a
    refine (tendsto_nhds_unique_of_frequently_eq (h.cont pos x.n a) ((c1 pos).mul (c2.mul (tendsto_finset_sum .univ fun j _ =>
      (c3 j (a, (condSwap s (D.a (tame ϰ))).2)).const_mul (coef 𝒱 Φ (g j))))) ((d pos).mono fun ψ h => ?_)).trans (mul_eq_zero_of_left z _)
    rw [h.1 a, e ()]; simp only [← h.2]
  filter_upwards [eventually_all.2 fun u => eventually_all.2 fun v => key (B.eig fin (.single v u 1))] with x h pos z
  refine pos.t_ne_zero (B.cc_φ fin) (ne_iff.2 ⟨cen N F 1, by rw [Base.φ, Set.indicator_of_mem (cen_mem F 1)]; exact Units.ne_zero _⟩) ?_
  ext a u v
  obtain ⟨a, rfl⟩ := scalePole_surj (-(2 * (x.n / 2 : ℕ))) a
  have e := TwoAux.tf_sum_smul_eq_sum_tM pos (T := {()}) (fun _ _ => B.cc_φ fin) fun _ => .single v u 1
  simp only [Finset.sum_singleton] at e
  replace e := e.trans (c := F.tM s 𝒱 x.χ (B.φ ϰ) u v) (by simp [Matrix.single_apply, ite_and])
  have := h u v pos z a
  rwa [boundaryValue_eq_at_scalePole, e] at this

end

theorem isScalars : IsScalars F 𝒱 D.u where
  congr s ϰ n χ χ' e := by
    simp only [u, ν, (D.meas ϰ).congr ϰ e, tv_congr_of_eq_on_norm_one (Φ := B.g ϰ) (fun k n => by simp [Base.g, Base.φ, n]) e]
  ne_zero s _ h := D.u_ne h s
  tendsto s _ h := (D.cont_u h s).mono fun _ c pos _ _ _ a b => (c pos).comp (tendsto_app.2 ⟨a, b⟩)
  product ϰ h := (eventually_inf_principal.1 (D.inv ϰ h)).mono fun x e pos => by
    rw [← e pos, B.nb_coef_eq_of_eig (B.eig_g h) pos]; simp only [u, ν, condSwap, cond_true, cond_false, Bool.not_true, fac, Prod.swap]; ring

variable {ϰ : I → Ch p} {Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]}

theorem fam_ν (fin : ∀ i, IsOfFinOrder (ϰ i)) (s) : (fun i x => D.ν s (ϰ i) x.χ) ∈ fam hS F 𝒱 ϰ := by
  cases s; swap; · exact one_mem _
  exact fam_inv (m := fun i => D.m (ϰ i)) (fam_glue fin fun τ => B.baseVector_mem_family hS D.h7 fin true (D.a τ)) (fun i => D.meas (ϰ i)) fun i => D.inv _ (fin i)

variable (h : ∀ i, Eig F 𝒱 (ϰ i) (Φ i)) (hf : IsCoef 𝒱 f) (int : ∀ k, f k ∈ W2 p) (e : ∀ k, f k = ∑ i, coef 𝒱 (Φ i) k) (s : Bool)
include h hf int e

theorem exists_vec : ∃ A ∈ CoefficientExtension₂.nulls _ (Z2 p) E, ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → ∀ a,
    va 𝔈 hS (A a) x.χ = ∑ i, tv F 𝒱 s (Φ i) x.n a x.χ / D.u s (ϰ i) x.n x.χ := by
  classical
  have fin := fun i => (h i).fin
  have key (b) {w} (hw : w ∈ fam hS F 𝒱 ϰ) := fam_ind hw (· ∈ overconvergentVectors hS F 𝒱 _) (fun i x a => B.nb s (coef 𝒱 (Φ i)) x (a, b))
    mem_ov_of_eventually_eq add_mem (fun a b => value_mul_mem_overconvergent a b) fun z => by
      obtain ⟨su, Ψ, cc, rfl⟩ := hf
      refine mem_ov_of_eventually_eq (B.nb_comp_mem_ov hS D.h7 (f := fun k => B.ω z * coef 𝒱 Ψ (cen N F z⁻¹ * k))
        ⟨fun _ n => cen_mul_mem.1 (su (right_ne_zero_of_mul n)), _, TwoAux.cc_map (TwoAux.cc_move cc (cen N F z⁻¹) 1) (B.ω z • ·) (smul_zero _),
          funext fun k => .symm ?_⟩ (fun _ => mul_mem (B.ω_mem z) (int _)) s (Prod.mk_left_injective b)) (.of_forall fun x a => B.baseVector_sum (fun k => ?_) _)
      · rw [coef_eq, OverconvergentVectorExistence.matrixCoeff_smul, ← coef_eq, TwoAux.coef_move, mul_one]
      · simp only [e, Finset.mul_sum, B.coef_cen (h _)]
  obtain ⟨A, hA, v⟩ := (overconvergentVectors hS F 𝒱 _).sum_mem (t := .image (fun i => tame (ϰ i)) .univ) fun τ _ => key (condSwap s (D.a τ)).2
    (fam_glue fin (w := fun τ' i x => if τ' = τ then D.ν (!s) (ϰ i) x.χ else 0) fun τ' => by split_ifs; exacts [D.fam_ν fin _, zero_mem _])
  have ne := eventually_all.2 fun i => D.u_ne (fin i) s
  refine ⟨A, hA, ?_⟩
  filter_upwards [pos_dense s (v.and ((eventually_all.2 fun i => D.factor (h i) s).and (eventually_pos_positiveFilter.and (ne.filter_mono positiveFilter_le_far)))), cont_null hS s hA,
    ne, eventually_all.2 fun i => D.cont_u (fin i) s] with x d c ne cu pos a
  refine tendsto_nhds_unique_of_frequently_eq (c a) (tendsto_finset_sum _ fun i _ => ((h i).cont pos _ _).div (cu i pos) (ne i pos))
    ((d pos).mono fun ψ ⟨v, fa, pos, ne⟩ => ?_)
  rw [v a, Finset.sum_apply, Finset.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.div_apply, fa i a, mul_div_cancel_left₀ _ (ne i (pos s))]; simp

theorem exists_unit {k} (hk : ‖f k‖ = 1) {A} (hA : A ∈ CoefficientExtension₂.nulls _ (Z2 p) E) (v : ∀ᶠ x in far 𝔈 K, F.PosOn s 𝒱 x.χ → ∀ a,
    va 𝔈 hS (A a) x.χ = ∑ i, tv F 𝒱 s (Φ i) x.n a x.χ / D.u s (ϰ i) x.n x.χ) : ∃ a, IsUnit (A a) := by
  by_contra! n
  have fin := fun i => (h i).fin
  obtain ⟨l, le, mul, low⟩ := exists_filter hS F 𝒱
  obtain ⟨ρ, ρ1, hρ⟩ := low _ A hA n
  obtain ⟨a, r, hr, un, er⟩ := B.exists_isUnit_va_eq_nb hS D.h7 hf int s hk
  have := fam_ind (mul_mem (fam_glue fin fun τ => B.baseVector_mem_family hS D.h7 fin s ((condSwap s (D.a τ)).1, a.2)) (D.fam_ν fin s)) (fun v => Low l (v · a.1))
    (fun i x a => tv F 𝒱 s (Φ i) x.n a x.χ / D.u s (ϰ i) x.n x.χ) (fun h e => h.mono ((e.filter_mono le).mono fun _ e => by rw [e]))
    (fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, max_lt a b, (h.and k).mono fun _ h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h.1 h.2)⟩)
    (fun h k => (mul _ k).1 _ h) fun z => ⟨ρ, ρ1, ?_⟩
  · refine (mul r hr).2 un (this.mono (.filter_mono le ?_))
    filter_upwards [er, eventually_pos_positiveFilter, positiveFilter_le_far (eventually_all.2 fun i => D.u_ne (fin i) s)] with x er pos ne
    rw [er, B.baseVector_sum (c := fun _ => 1) (g := fun i => coef 𝒱 (Φ i)) (by simpa using e)]
    refine (congrArg norm (Finset.sum_congr rfl fun i _ => ?_)).le
    rw [← mul_div_assoc, eq_div_iff (ne i (pos s))]
    simp only [Pi.mul_apply, B.nb_coef_eq_of_eig (h i) pos, B.nb_coef_eq_of_eig (B.eig_g (fin i)) pos, u]; ring
  filter_upwards [hρ, le eventually_pos_positiveFilter, le (positiveFilter_le_far v), le (positiveFilter_le_far ev_isFar)] with x hρ pos v ⟨j, hx⟩
  have bd : ‖∑ i, (D.u s (ϰ i) x.n x.χ)⁻¹ • tf F 𝒱 s x.χ (Φ i)‖ ≤ ρ := M.norm_le_iff.2 fun a => by
    obtain ⟨a, rfl⟩ := scalePole_surj (-(2 * (x.n / 2 : ℕ))) a
    have := hρ a
    simp only [v (pos s), boundaryValue_eq_at_scalePole, div_eq_inv_mul, ← smul_eq_mul (α := ℂ_[p]), ← map_smul, ← map_sum] at this
    exact this
  obtain ⟨c, hc, pl⟩ : ∃ c : ℂ_[p], ‖c‖ = 1 ∧ ∀ i, (ϰ i z).1 • tf F 𝒱 s x.χ (Φ i) = c • F.pull (cen N F z⁻¹) 1 (tf F 𝒱 s x.χ (Φ i)) := by
    refine ⟨x.χ (cen N F z⁻¹).det * B.ω z, by rw [norm_mul, B.norm_ω, Pow.norm_of_sub_one (hx.pro _ (cen_mem F _).2), mul_one], fun i => ?_⟩
    have cc (c : ℂ_[p]) := TwoAux.cc_map (h i).cc (c • ·) (smul_zero _)
    have := boundaryVector_eq_smul_pull (pos s) (cc (B.ω z)) (cc (ϰ i z)) (cen N F z⁻¹) 1 fun k => by
      rw [coef_eq, coef_eq, OverconvergentVectorExistence.matrixCoeff_smul, OverconvergentVectorExistence.matrixCoeff_smul, mul_one]; exact (B.coef_cen (h i) z k).symm
    simpa only [boundaryVector_smul (pos s) (h i).cc, map_smul, smul_smul, mul_one] using this
  simp only [boundaryValue_eq_at_scalePole, div_eq_inv_mul, ← smul_eq_mul (α := ℂ_[p]), ← map_smul, ← map_sum]
  refine M.norm_le_iff.1 ?_ _
  simp only [smul_comm (ϰ _ z).1 (D.u _ _ _ _)⁻¹, pl, smul_comm (D.u _ _ _ _)⁻¹ c, ← Finset.smul_sum]
  rw [norm_smul, hc, one_mul]; simp only [← map_smul, ← map_sum]
  exact (𝔈.norm_pull (F.isUnit_mulMat _ _) _).trans_le bd

end Sc

theorem exists_eig {ϰ : Ch p} {Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]} (cc : IsCc Φ) (h : ∀ z k, Φ (cen N F z * k) = (ϰ z⁻¹).1 • Φ k) :
    ∃ ϰ, Eig F 𝒱 ϰ ((cpt K N).indicator Φ) := by
  by_cases z : Φ = 0; · exact ⟨1, .one, cc_ind cc.1, by simp [z], by simp [z]⟩
  obtain ⟨k, hk⟩ := ne_iff.1 z
  refine ⟨ϰ, isOfFinOrder_iff.2 (.desc _ _ ?_ ((smul_left_injective ℂ_[p] hk).comp Units.val_injective)), cc_ind cc.1,
    fun _ h => Set.indicator_of_notMem h _, fun z k => by by_cases m : k ∈ cpt K N <;> simp [cen_mul_mem, m, h]⟩
  have c : Continuous (cen N F) := Continuous.units_map _ (OverconvergentVectorExistence.continuous_scalar F)
  simpa only [comp_def, h, inv_inv] using cc.1.comp_continuous ((c.comp continuous_inv).mul_const k)

include B in
theorem exists_sum {s χ} (pos : F.PosOn s 𝒱 χ) (f : GL (Fin N) K → ℂ_[p]) (w : Ch p → ℂ_[p]) (n a) : ∃ c, ∀ (I : Type) [Fintype I] (ϰ : I → Ch p)
    (Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]), (∀ i, IsCc (Φ i)) → (∀ i z k, Φ i (cen N F z * k) = (ϰ i z⁻¹).1 • Φ i k) →
    (∀ k, f k = ∑ i, coef 𝒱 (Φ i) k) → ∑ i, tv F 𝒱 s (Φ i) n a χ / w (ϰ i) = c := by
  obtain ⟨L, hL⟩ := exists_linearMap_boundaryVector pos
  obtain ⟨W, hW⟩ : ∃ W : ((Z2 p)ˣ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ ϰ : Ch p, W (fun z => (ϰ z).1) = (w ϰ)⁻¹ := by
    have li : LinearIndependent ℂ_[p] fun (ϰ : Ch p) z => (ϰ z).1 := (linearIndependent_monoidHom (Z2 p)ˣ ℂ_[p]).comp (Units.coeHom _).comp
      fun _ _ => (MonoidHom.cancel_left Units.val_injective).1
    obtain ⟨W, e⟩ := LinearMap.dualMap_surjective_of_injective li (Finsupp.linearCombination ℂ_[p] w⁻¹)
    exact ⟨W, fun ϰ => by simpa using LinearMap.congr_fun e (.single ϰ 1)⟩
  refine ⟨at' (scalePole (-(2 * (n / 2 : ℕ))) a) (L fun k => W fun z => B.ω z * f (cen N F z⁻¹ * k)), fun I _ ϰ Φ cc h e => ?_⟩
  simp only [boundaryValue_eq_at_scalePole, ← hL _ (cc _), div_eq_inv_mul, ← smul_eq_mul (w _)⁻¹, ← map_smul, ← map_sum]
  congr 2; funext k
  have : (fun z => B.ω z * f (cen N F z⁻¹ * k)) = ∑ i, coef 𝒱 (Φ i) k • fun z => (ϰ i z).1 := funext fun z => by
    rw [e, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [coef_eq, B.coefficient_central, ← mul_assoc, B.ω_inv, one_mul, h, inv_inv, OverconvergentVectorExistence.matrixCoeff_smul, mul_comm]; rfl
  rw [this]; simp [hW, mul_comm]

end ArtinSoluble.L.Vec.GroupRingFactorisation
