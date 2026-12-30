import Gln.GaussianModel.Cohomology.Classes.BaseChange.SplitSequences
import Gln.GaussianModel.Cohomology.Classes.BaseChange.FiniteCoefficients
import Gln.GaussianModel.Cohomology.Classes.Pushforward
import Gln.GaussianModel.Cohomology.Classes.Pullback
import Gln.GaussianModel.Cohomology.Rank.Tensor

noncomputable section
open CategoryTheory Function GaussianCohomology RamanujanBound Variety

namespace RamanujanBound.Variety.Rep
variable {k K : Type} [Field k] [Field K] {X : Variety k} {Y : Variety K} {Λ Λ' N : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N] {E : X.Rep Λ} (φ : Λ →ₐ[k] N) [Norm Λ] [Neumann Λ] [Norm N] [Neumann N] [Norm Λ'] [Neumann Λ']

theorem IsChange.dimH {f : Map Y X} {φ : Λ →+* Λ'} {E' : Y.Rep Λ'} {u : E → E'} (c : IsChange f φ E E' u) (i : ℕ) (g : X.G) :
    E'.dimH i (f.deg g) = E.dimH i g := ((c.H i).induced g).realModuleDim_eq_of_isInduced

@[simp] theorem dimH_map (E : X.Rep Λ) : (E.map φ).dimH = E.dimH := funext₂ (E.isMap φ).change.dimH

variable [X.Projective] [Y.Projective]

@[simp] theorem size_map (E : X.Rep Λ) : (E.map φ).size = E.size := by simp only [size, total, dimH_map]

theorem sum_dimH_congr {E' : Y.Rep Λ'} {g : X.G} {g' : Y.G} (e : ∀ i, E'.dimH i g' = E.dimH i g) (a : ℕ → ℝ) :
    ∑ i ∈ .range Y.width, a i * E'.dimH i g' = ∑ i ∈ .range X.width, a i * E.dimH i g := by
  refine Finset.sum_congr_of_eq_on_inter (fun i _ n => ?_) (fun i _ n => ?_) (by simp [e])
  · have := degreeCohomology_eq_bot_iff.1 (E.degreeCohomology_eq_bot_of_width_le (i := i) (by simpa using n) g)
    rw [e, dimH, realDim_of_subsingleton, mul_zero]
  · have := degreeCohomology_eq_bot_iff.1 (E'.degreeCohomology_eq_bot_of_width_le (i := i) (by simpa using n) g')
    rw [← e, dimH, realDim_of_subsingleton, mul_zero]

theorem exists_size_le_of_dimH (d : Y.G → X.G) : ∃ C ≥ (0 : ℝ), ∀ (R R' : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] (E : X.Rep R) (E' : Y.Rep R'), E.IsSheaf → (∀ g i, E'.dimH i g = E.dimH i (d g)) → E'.size ≤ C * E.size := by
  choose C p h using exists_total_le (X := X)
  refine ⟨∑ n ∈ .range Y.width, C (d (n • Y.pol)), Finset.sum_nonneg fun _ _ => p _, fun R R' _ _ _ _ _ _ _ _ E E' s e => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun n _ => le_of_eq_of_le (by simpa only [one_mul, total] using sum_dimH_congr (e _) fun _ => 1) (h _ R E s)

end RamanujanBound.Variety.Rep

namespace GaussianCohomology

theorem Conjugate.of_copy {α R : Type} [GaussianFoundations.Laurent.OpField R] {φ ψ : α → R} (h : ∀ s : Finset α, ∃ g : GaussianFoundations.Laurent.Sym, ∀ x ∈ s, ψ x = g • φ x) :
    Conjugate φ ψ := fun s => by
  obtain ⟨g, e⟩ := h s
  obtain ⟨x, hx⟩ := Set.countable_iff_exists_subset_range.1 (s.countable_toSet.image φ)
  obtain ⟨θ, u, -, w⟩ := GaussianFoundations.Laurent.OpField.swaps g ∅ x Set.countable_empty nofun
  exact ⟨θ, u, fun a m => let ⟨n, hn⟩ := hx ⟨a, m, rfl⟩; by rw [e a m, ← hn, w]⟩

namespace ClassSpace
open Rep
variable {k K L : Type} [Field k] [Field K] [Field L] {X Y : Variety k} {X' Y' : Variety K} {X'' : Variety L}
  [X.Projective] [Y.Projective] [X'.Projective] [Y'.Projective] [X''.Projective] {R S U R' S' R'' : Type}
  [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring U] [Algebra k U] [Norm U] [Neumann U]
  [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] [Ring S'] [Algebra K S'] [Norm S'] [Neumann S'] [Ring R''] [Algebra L R''] [Norm R''] [Neumann R'']

def map (φ : R →ₐ[k] S) : ClassSpace X R →L[ℝ] ClassSpace X S := lift Rep.IsSheaf fun E => (E.map φ).cl

@[irreducible] def change (f : Map X' X) (φ : R →+* R') : ClassSpace X R →L[ℝ] ClassSpace X' R' :=
  Classical.epsilon fun T => ∀ (E : X.Rep R) (E' : X'.Rep R') u, IsChange f φ E E' u → E.IsSheaf → T E.cl = E'.cl

theorem change_spec (f : Map X' X) : ∃ C ≥ (0 : ℝ), ∀ (R R' : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] (φ : R →+* R'), f.Changes φ → (∀ x : ClassSpace X R, ‖change f φ x‖ ≤ C * ‖x‖) ∧
      ∀ (E : X.Rep R) (E' : X'.Rep R') u, IsChange f φ E E' u → E.IsSheaf → change f φ E.cl = E'.cl := by
  by_cases o : Surjective f.deg
  case neg => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ c => (o c.bijective.2).elim⟩
  obtain ⟨C, p, hC⟩ := exists_norm_cl_le (X.ample_pol.comap f o) (f.deg 0)
  obtain ⟨D, q, hD⟩ := exists_size_le_of_dimH (surjInv o)
  refine ⟨C * D, mul_nonneg p q, fun R R' _ _ _ _ _ _ _ _ φ c => ?_⟩
  choose F u d using Rep.exists_change c
  obtain ⟨T, b, e⟩ := exists_lift (μ := fun E => (F E).cl) (fun A B C s a _ c => ((d A).short (d B) (d C) s).cl ((d A).isSheaf a) ((d C).isSheaf c))
    (mul_nonneg p q) fun E r => (hC R' _ ((d E).regularFrom r)).trans <| by
      grw [hD R R' E (F E) (r.isSheaf X.ample_pol) fun g i => by rw [← (d E).dimH, surjInv_eq o], mul_assoc]
  have v (E : X.Rep R) (E' : X'.Rep R') (u) (c : IsChange f φ E E' u) (s : E.IsSheaf) : T E.cl = E'.cl := (e E s).trans ((d E).like_self c).cl
  have w : ∀ (E : X.Rep R) (E' : X'.Rep R') u, IsChange f φ E E' u → E.IsSheaf → change f φ E.cl = E'.cl := by
    unfold change
    exact Classical.epsilon_spec (p := fun T : ClassSpace X R →L[ℝ] ClassSpace X' R' => ∀ E E' u, IsChange f φ E E' u → E.IsSheaf → T E.cl = E'.cl) ⟨T, v⟩
  obtain rfl : T = change f φ := ext_sheaf fun E s => (e E s).trans (w _ _ _ (d E) s).symm
  exact ⟨b, w⟩

theorem exists_norm_change_le (f : Map X' X) : ∃ C ≥ (0 : ℝ), ∀ (R R' : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] (φ : R →+* R'), f.Changes φ → ∀ x : ClassSpace X R, ‖change f φ x‖ ≤ C * ‖x‖ :=
  let ⟨C, p, h⟩ := change_spec f; ⟨C, p, fun R R' _ _ _ _ _ _ _ _ φ c => (h R R' φ c).1⟩

section
variable {f : Map X' X} {g : Map Y' Y} {φ : R →+* R'}

theorem _root_.RamanujanBound.Variety.Rep.IsChange.cl {E : X.Rep R} {E' : X'.Rep R'} {u} (c : IsChange f φ E E' u) (s : E.IsSheaf) : change f φ E.cl = E'.cl :=
  let ⟨_, _, h⟩ := change_spec f; (h R R' φ c.changes).2 E E' u c s

@[simp] theorem change_id (φ : R →ₐ[k] S) : change (.id X) (φ : R →+* S) = map φ :=
  have e (E : X.Rep R) := (E.isMap φ).change.cl
  ext_sheaf fun E s => (e E s).trans (lift_cl (μ := fun E => (E.map φ).cl) ⟨_, e⟩ s).symm

theorem change_change {f' : Map X'' X'} {ψ : R' →+* R''} (c : f.Changes φ) (d : f'.Changes ψ) (x : ClassSpace X R) :
    change f' ψ (change f φ x) = change (f.comp f') (ψ.comp φ) x := by
  refine DFunLike.congr_fun (ext_sheaf (S := change f' ψ ∘L change f φ) fun E s => ?_) x
  obtain ⟨E', _, a⟩ := E.exists_change c
  obtain ⟨_, _, b⟩ := E'.exists_change d
  rw [ContinuousLinearMap.comp_apply, a.cl s, b.cl (a.isSheaf s), (a.comp b).cl s]

theorem change_map (c : f.Changes φ) (ψ : S →ₐ[k] R) (x : ClassSpace X S) : change f φ (map ψ x) = change f (φ.comp ψ) x := by
  rw [← change_id]; exact change_change (X.changes_id ψ) c x

theorem map_change (c : f.Changes φ) (ψ : R' →ₐ[K] S') (x : ClassSpace X R) : map ψ (change f φ x) = change f ((ψ : R' →+* S').comp φ) x := by
  rw [← change_id]; exact change_change c (X'.changes_id ψ) x

theorem change_twist (c : f.Changes φ) (a : X.G) (x : ClassSpace X R) : change f φ (twist a x) = twist (f.deg a) (change f φ x) := by
  refine DFunLike.congr_fun (ext_sheaf (S := change f φ ∘L twist a) (T := twist (f.deg a) ∘L change f φ) fun E s => ?_) x
  obtain ⟨E', _, d⟩ := E.exists_change c
  simp only [ContinuousLinearMap.comp_apply, twist_cl, d.cl s, (d.twist a).cl (s.twist a)]

theorem chi_change (c : f.Changes φ) (x : ClassSpace X R) : chi (change f φ x) = chi x := by
  refine DFunLike.congr_fun (ext_sheaf (S := chi ∘L change f φ) fun E s => ?_) x
  obtain ⟨E', _, d⟩ := E.exists_change c
  rw [ContinuousLinearMap.comp_apply, d.cl s, chi_cl s, chi_cl (d.isSheaf s)]
  exact sum_dimH_congr (fun i => by rw [← d.dimH, map_zero]) _

theorem change_ord_of (c : f.Changes φ) {V : X.Mod} {V' : X'.Mod} (hV : X.Coherent V) (i : V →ₛₗ[f.ring] V') (mem : ∀ g, ∀ m ∈ V.deg g, i m ∈ V'.deg (f.deg g))
    (hi : ∀ σ, f.Ground σ → Induces σ i) : change f φ (ord R V) = ord R' V' :=
  let ⟨σ, h, e⟩ := c
  let ⟨_, d, _⟩ := exists_change_times h e V V' i mem (hi σ h) (IsInduced.self φ).induces
  d.cl (isSheaf_times R hV)

theorem change_ord (c : f.Changes φ) {V : X.Mod} (hV : X.Coherent V) : change f φ (ord R V) = ord R' (f.pull V) :=
  change_ord_of c hV (f.toPull V) (fun _ _ => f.toPull_mem) fun _ h => h.toPull V

theorem change_one (c : f.Changes φ) : change f φ (1 : ClassSpace X R) = 1 :=
  change_ord_of (V := X.O) (V' := X'.O) c .of_finite f.ring.toSemilinearMap (fun _ _ => f.map_mem) fun _ h => h.induces

theorem change_push (c : f.Changes φ) (d : g.Changes φ) (p : Map Y X) (p' : Map Y' X') [p.Linear] [p'.Linear] (e : p.comp g = f.comp p') (y : ClassSpace Y R) :
    change f φ (push p y) = push p' (change g φ y) := by
  refine DFunLike.congr_fun (ext_regular (S := change f φ ∘L push p) (T := push p' ∘L change g φ) (.inl (X.generated_pol.comap p)) (p.deg 0) 0
    fun E (s : E.IsSheaf) r => ?_) y
  have ⟨_, h, _⟩ := c
  have deg (a) : g.deg (p.deg a) = p'.deg (f.deg a) := congr(($e).deg a)
  obtain ⟨E', _, a⟩ := E.exists_change d
  obtain ⟨_, b, -⟩ := (a.H 0).exists_push c p p' e
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a.cl s, push_cl p s X.polarises_pol r, b.cl (isSheaf_push p X.polarises_pol r),
    push_cl p' (g := f.deg 0) (a.isSheaf s) (h.polarises X.polarises_pol) (by simpa only [deg] using a.regularFrom r)]

theorem change_pull (c : f.Changes φ) (d : g.Changes φ) (p : Map Y X) (p' : Map Y' X') [p.Linear] [p'.Linear] [p.FiniteTor] [p'.FiniteTor]
    (e : p.comp g = f.comp p') (x : ClassSpace X R) : change g φ (pull p x) = pull p' (change f φ x) := by
  obtain ⟨n, h, h'⟩ := ((eventually_syzygy p 0).and (eventually_syzygy p' 0)).exists
  refine DFunLike.congr_fun (ext_syzygy (S := change g φ ∘L pull p) (T := pull p' ∘L change f φ) n fun E s => ?_) x
  obtain ⟨E', _, a⟩ := E.exists_change c
  obtain ⟨_, b, -⟩ := a.exists_pull d p p' e
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a.cl s.isSheaf, pull_cl p s.isSheaf (h R E s).1, b.cl (h R E s).2,
    pull_cl p' (a.isSheaf s.isSheaf) (h' R' E' (a.syzygy s)).1]

theorem exists_change_inverse (f : Map X' X) : ∃ C ≥ (0 : ℝ), ∀ (R R' : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] (φ : R →+* R'), f.Changes φ → Bijective φ →
      ∃ T : ClassSpace X' R' →L[ℝ] ClassSpace X R, (∀ x, ‖T x‖ ≤ C * ‖x‖) ∧ T ∘L change f φ = .id ℝ _ ∧ change f φ ∘L T = .id ℝ _ := by
  by_cases o : Surjective f.deg
  case neg => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ c => (o c.bijective.2).elim⟩
  have am := X.ample_pol.comap f o
  obtain ⟨n, hn⟩ := (eventually_regularFrom X'.ample_pol am (.inr am) 0 0).exists
  obtain ⟨C, p, hC⟩ := exists_norm_cl_le X.ample_pol (n • X.pol)
  obtain ⟨D, q, hD⟩ := exists_size_le_of_dimH f.deg
  refine ⟨C * D, mul_nonneg p q, fun R R' _ _ _ _ _ _ _ _ φ c i => ?_⟩
  choose F u d b using exists_restrict c i.2
  have reg {E : X'.Rep R'} {n : ℕ} (r : E.RegularFrom (f.deg X.pol) (0 + n • f.deg X.pol)) : (F E).RegularFrom X.pol (n • X.pol) :=
    fun m => (d E).fine_of i (b E) (by simpa using r m)
  have sh {E : X'.Rep R'} (s : E.IsSheaf) : (F E).IsSheaf := let ⟨_, r⟩ := (s.eventually am 0).exists; (reg r).isSheaf X.ample_pol
  obtain ⟨T, l, e⟩ := exists_lift (μ := fun E => (F E).cl) (fun _ _ _ s x _ z => (IsChange.short_of d b s).cl (sh x) (sh z))
    (mul_nonneg p q) fun E r => (hC R _ (reg (hn R' E r))).trans <| by
      grw [hD R' R E (F E) (r.isSheaf X'.ample_pol) fun g i => ((d E).dimH i g).symm, mul_assoc]
  refine ⟨T, l, ext_sheaf fun E s => ?_, ext_sheaf fun E s => (congrArg (change f φ) (e E s)).trans ((d E).cl (sh s))⟩
  obtain ⟨E', v, a⟩ := E.exists_change c
  rw [ContinuousLinearMap.comp_apply, a.cl s, e E' (a.isSheaf s)]
  exact ((d E').like_of a (b E') (a.induces.bijective_self i) (.refl _)).cl

theorem bijective_change (c : f.Changes φ) (b : Bijective φ) : Bijective (change f φ) :=
  let ⟨_, _, h⟩ := exists_change_inverse f
  let ⟨T, _, l, r⟩ := h R R' φ c b
  bijective_iff_has_inverse.2 ⟨T, DFunLike.congr_fun l, DFunLike.congr_fun r⟩

theorem exists_norm_le_change (f : Map X' X) : ∃ C ≥ (0 : ℝ), ∀ (R R' : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R]
    [Ring R'] [Algebra K R'] [Norm R'] [Neumann R'] (φ : R →+* R'), f.Changes φ → Bijective φ → ∀ x : ClassSpace X R, ‖x‖ ≤ C * ‖change f φ x‖ :=
  let ⟨C, p, h⟩ := exists_change_inverse f
  ⟨C, p, fun R R' _ _ _ _ _ _ _ _ φ c b x => let ⟨_, n, l, _⟩ := h R R' φ c b; congr(‖$l x‖).ge.trans (n _)⟩

end

variable (φ : R →ₐ[k] S) {E : X.Rep R} (x : ClassSpace X R)

theorem _root_.RamanujanBound.Variety.Rep.IsMap.cl {φ : R →ₐ[k] S} {E' : X.Rep S} {u} (c : IsMap φ E E' u) (s : E.IsSheaf) : map φ E.cl = E'.cl := by
  rw [← change_id, c.change.cl s]

theorem map_cl (s : E.IsSheaf) : map φ E.cl = (E.map φ).cl := (E.isMap φ).cl s

theorem norm_map_le : ‖map φ x‖ ≤ ‖x‖ := by
  obtain ⟨T, b, e⟩ := exists_lift (μ := fun E : X.Rep R => map φ E.cl) (fun _ _ _ s a _ c => by simp only [s.cl a c, map_add]) zero_le_one fun E r => by
    simpa [map_cl φ (r.isSheaf X.ample_pol)] using norm_cl_le (r.map φ)
  simpa [ext_sheaf e] using b x

@[simp] theorem map_id : map (.id k R) x = x := DFunLike.congr_fun (ext_sheaf (T := .id ℝ _) fun E => (IsMap.id E).cl) x

@[simp] theorem map_map (ψ : S →ₐ[k] U) (x : ClassSpace X R) : map ψ (map φ x) = map (ψ.comp φ) x := by
  simp only [← change_id]; exact change_change (X.changes_id φ) (X.changes_id ψ) x

@[simp] theorem map_twist (g : X.G) (x : ClassSpace X R) : map φ (twist g x) = twist g (map φ x) := by
  simp only [← change_id]; exact change_twist (X.changes_id φ) g x

@[simp] theorem chi_map : chi (map φ x) = chi x := by rw [← change_id, chi_change (X.changes_id φ)]

theorem map_ord {V : X.Mod} (c : X.Coherent V) : map φ (ord R V) = ord S V :=
  (map_cl φ (isSheaf_times R c)).trans (like_map_times φ V (.self _)).cl

@[simp] protected theorem map_one : map φ (1 : ClassSpace X R) = 1 := map_ord φ .of_finite

@[simp] theorem map_push (f : Map Y X) [f.Linear] (y : ClassSpace Y R) : map φ (push f y) = push f (map φ y) := by
  simp only [← change_id]; exact change_push (X.changes_id φ) (Y.changes_id φ) f f rfl y

@[simp] theorem map_pull (f : Map Y X) [f.Linear] [f.FiniteTor] (x : ClassSpace X R) : map φ (pull f x) = pull f (map φ x) := by
  simp only [← change_id]; exact change_pull (X.changes_id φ) (Y.changes_id φ) f f rfl x

theorem map_of_conjugate {φ ψ : R →ₐ[k] S} (c : Conjugate φ ψ) (x : ClassSpace X R) : map φ x = map ψ x :=
  DFunLike.congr_fun (ext_regular (.inl X.generated_pol) 0 0 fun _ s r => by rw [map_cl φ s, map_cl ψ s, (r.like_of_conjugate X.polarises_pol c).cl]) x

theorem map_of_copy {F : Type} [GaussianFoundations.Laurent.OpField F] [Algebra k F] {φ ψ : R →ₐ[k] F} (g : GaussianFoundations.Laurent.Sym) (e : ∀ r, ψ r = g • φ r) (x : ClassSpace X R) :
    map ψ x = map φ x := (map_of_conjugate (.of_copy fun _ => ⟨g, fun r _ => e r⟩) x).symm

end ClassSpace
end GaussianCohomology
