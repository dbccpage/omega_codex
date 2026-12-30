import Gln.GaussianModel.Cohomology.Lifting.Sections.Syzygy
import Gln.GaussianModel.Cohomology.Lifting.Sections.LineBundleSections

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety TensorProduct Function CategoryTheory
open scoped Matrix Kronecker

variable {k : Type} [Field k] {X : Variety k} {R S N ι κ μ σ : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype σ] {b g : X.G} {t : X.A}

variable (S κ μ t) in
structure Quiver (δ : X.G) where
  (x y z : X.A →ₗ[k] S)
  left : ∀ a ∈ X.deg 0, ∀ a' ∈ X.deg δ, x (a * a') = z a * x a'
  right : ∀ a ∈ X.deg δ, ∀ a' ∈ X.deg 0, x (a * a') = x a * y a'
  gen : κ → μ → S
  generates (L : Submodule S (μ → S)) : (∀ i, gen i ∈ L) → (∀ v ∈ L, (v · * z t) ∈ L) → ∀ v : μ → S, (v · * z 1) ∈ L

namespace Quiver

variable (Q : Quiver S κ μ t (g - b)) (P : Pairing k S R N) [DecidableEq κ] [DecidableEq ι]

def wild : (frees X S κ g).Part (-b) →ₗ[S] μ → S where
  toFun z q := ∑ i, joint (.id k S) (.mulLeft k (Q.gen i q) ∘ₗ Q.x) (z.1 i)
  map_add' _ _ := funext (by simp [Finset.sum_add_distrib])
  map_smul' s z := by rw [Rep.Part.val_smul, act_frees]; exact funext (by simp [joint_coeff, Finset.mul_sum])

theorem wild_mul {a : X.A} (h : a ∈ X.deg 0) (z q) : Q.wild (Rep.mulPart _ ⟨0, a, h⟩ _ _ (add_zero _) z) q = Q.wild z q * Q.y a := by
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_mul ..).symm
  change joint _ _ (a • z.1 i) = _
  exact Mod.times_induction (mem_frees.1 z.2 i) (fun a' m s => by simp [smul_tmul', mul_comm a, Q.right a' (neg_add_eq_sub b g ▸ m) a h, mul_assoc]) (by simp +contextual [add_mul])

variable (ι) in
def both : (κ → Up P (frees X R ι (-b)) g) →ₗ[N] ι × μ → N := LinearMap.lsum N _ ℕ fun i => Induced.lift
  ⟨⟨fun y p => P.left (Q.gen i p.2) * value P Q.x (y.1 p.1), fun _ _ => funext (by simp [mul_add])⟩, fun r y => by
    dsimp only; rw [Rep.Part.val_smul, act_frees]; exact funext (by simp [joint_coeff, (P.commute _ _).left_comm])⟩

theorem both_single (i) {y} (h : y ∈ (frees X R ι (-b)).deg g) :
    Q.both ι P (Pi.single i (toUp P (frees X R ι (-b)) g y)) = fun p => P.left (Q.gen i p.2) * value P Q.x (y p.1) := by
  rw [both, LinearMap.lsum_piSingle, ← of_eq_toUp P (frees X R ι (-b)) g ⟨y, h⟩]; exact Induced.lift_of ..

theorem value_smul {x y z : X.A →ₗ[k] S} {g g'} (e : ∀ a ∈ X.deg g, ∀ b ∈ X.deg g', z (a * b) = x a * y b) {a v} (ha : a ∈ X.deg g) (hv : v ∈ X.O.timesDeg R g') :
    value P z (a • v) = P.left (x a) * value P y v := by
  simpa [Algebra.smul_def] using value_mul P e (Mod.tmul_mem_times (M := X.O) ha 1) hv

theorem both_row (z) {y} (h : y ∈ (frees X R ι (-b)).deg b) (p) :
    Q.both ι P (row P (frees X R ι (-b)) g (Rep.Part.val (E := frees X S κ g) z) y) p = P.left (Q.wild z p.2) * value P Q.y (y p.1) := by
  rw [← Finset.univ_sum_single (row P (frees X R ι (-b)) g z.1 y), map_sum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans ((congrArg (· * _) (map_sum P.left ..)).trans (Finset.sum_mul ..)).symm
  unfold row
  refine Mod.times_induction (mem_frees.1 z.2 i) (fun a m s => ?_) (by simp +contextual [Pi.single_add, add_mul])
  rw [mul_tmul, Pi.single_smul', map_smul, both_single _ _ _ ((frees X R ι (-b)).smul_mem' m h (by abel))]
  simp [value_smul P Q.right (neg_add_eq_sub b g ▸ m) (add_neg_cancel b ▸ mem_frees.1 h p.1), mul_assoc]

variable [Norm N] [Neumann N]

theorem linearMapRealRank_both (ht : t ∈ X.deg 0) {E : X.Rep R} (f : E ⟶ frees X R ι (-b)) {e : σ → E} {m : ∀ i, e i ∈ E.deg (- -g)} (onto : Surjective ((evHom m).part g)) :
    linearMapRealRank (Q.both ι P ∘ₗ up κ P g f) = Fintype.card μ * mrank ((Matrix.of fun s => f (e s)).map (value P Q.x)) := by
  classical
  have mem (s) : e s ∈ E.deg g := neg_neg g ▸ m s
  have deg {y} (h : y ∈ E.deg g) (l) : f y l ∈ X.O.timesDeg R (g - b) := sub_eq_add_neg g b ▸ mem_frees.1 (f.mod.map_mem h) l
  rw [mul_comm, ← mrank_one (R := N), ← mrank_kronecker (.id N) _ (by simp [Matrix.one_apply, apply_ite])]
  refine congrArg (fun A : Submodule N _ => rdim N A) (le_antisymm (range_le fun i y h => ?_) ((range_vecMulLinear _).trans_le (Submodule.span_le.2 ?_)))
  · obtain ⟨c, w⟩ := onto ⟨y, h⟩
    have : f y = c.1 ᵥ* .of fun s => f (e s) := (congrArg f congr(($w).1).symm).trans ((hom_ev f e c.1).trans (ev_frees ..))
    rw [LinearMap.comp_apply, up_single, both_single _ _ _ (f.mod.map_mem h), this]
    exact ⟨fun p => P.left (Q.gen i p.2) * value P Q.z (c.1 p.1), funext fun p => by
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum, mul_assoc,
        value_mul P Q.left (add_neg_cancel g ▸ mem_frees.1 c.2 _) (deg (mem _) _)]⟩
  rintro _ ⟨⟨s, q⟩, rfl⟩
  let L : Submodule S (μ → S) := ⟨⟨⟨{v | ∀ y ∈ E.deg g, (fun p => P.left (v p.2) * value P Q.x (f y p.1)) ∈ (Q.both ι P ∘ₗ up κ P g f).range},
    fun u v y h => by convert add_mem (u y h) (v y h); simp [add_mul]⟩, fun _ _ => ⟨0, funext (by simp)⟩⟩,
    fun c _ u y h => by convert Submodule.smul_mem _ (P.left c) (u y h); simp [mul_assoc]⟩
  refine Set.mem_of_eq_of_mem (funext fun p => ?_) (Q.generates L (fun i y h => ⟨Pi.single i (toUp P E g y), ?_⟩) (fun v u y h => ?_) (Pi.single q 1) _ (mem s))
  · rw [map_mul, mul_assoc, ← value_smul P Q.left X.one_mem (deg (mem s) _)]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [LinearMap.comp_apply, up_single, both_single _ _ _ (f.mod.map_mem h)]
  · convert u _ (E.smul_mem' ht h (zero_add g)) using 2
    rw [map_mul, mul_assoc, ← value_smul P Q.left ht (deg h _), f.hom.map_smul]; rfl

variable [X.Projective] [Norm R] [Neumann R] [Norm S] [Neumann S] {r c : ℕ} {m : ℕ → ℕ} {V : X.System (Fin (r + 1))}

theorem exists_matrix (T : Thick c m V) (Q : Quiver S κ μ T.t (g - b)) (e : b + (c + r) • V.deg = g) {l : ℕ} (le : Fintype.card κ * m (c + r) ≤ l)
    {ν : X.Rep R → ℝ} (add : Rep.AdditiveOn (Reg V.deg (g + c • V.deg)) ν)
    (rank : ∀ {p n : ℕ} (d : Matrix (Fin p) (Fin n) (X.A ⊗[k] R)), (∀ s t, d s t ∈ X.O.timesDeg R (g - b)) → ∀ {K : X.Rep R} (u : K ⟶ frees X R (Fin p) (-g)),
      Injective u.hom → Exact u.hom (· ᵥ* d) → Reg V.deg (g + c • V.deg) K → Fintype.card μ * mrank (d.map (value P Q.x)) = ν (frees X R (Fin p) (-g)) - ν K) :
    ∃ d : Matrix (Fin l) κ (X.A ⊗[k] S), (∀ j i, d j i ∈ X.O.timesDeg S (g - b)) ∧
      ∀ E, Reg V.deg (b - r • V.deg) E → linearMapRealRank (act P E b g d) = Fintype.card κ * E.chi g - ν E := by
  have sub {n : ℕ} {E : X.Rep R} (f : E ⟶ frees X R (Fin n) (-b)) (inj : Injective f.hom) (reg : Reg V.deg (b + c • V.deg) E) :
      linearMapRealRank (Q.both _ P ∘ₗ up κ P g f) = ν E := by
    replace reg : Reg V.deg (g - r • V.deg) E := reg.add 0 (by rw [← e]; module)
    obtain ⟨p, x, o, onto, short, ker⟩ := reg.exists_cover T.ample T.regular
    rw [Q.linearMapRealRank_both P T.mem f (onto 0 _ (by simp)), rank _ (fun s => sub_eq_add_neg g b ▸ mem_frees.1 (f.mod.map_mem (neg_neg g ▸ o s))) (Rep.fromKer (evHom o))
      Subtype.val_injective (fun z => .trans ?_ (Mod.exact_incl (evHom o).mod z)) ker, add short ker (reg_sums T.regular) (reg.add (r + c)), add_sub_cancel_left]
    exact (((hom_ev f x z).trans (ev_frees ..)).symm.congr_left).trans (map_eq_zero_iff _ inj)
  obtain ⟨d, z, gen⟩ := T.exists_rows P Q.wild.ker (fun z (h : _ = _) => funext fun q => (Q.wild_mul T.mem z q).trans (by simp [h])) (by rw [← e]; abel) le
  refine ⟨.of fun i => (d i).1, fun j => neg_add_eq_sub b g ▸ mem_frees.1 (d j).2, fun E reg => ?_⟩
  obtain ⟨n, x, o, onto, short, ker⟩ := reg.exists_cover T.ample T.regular
  have free : Reg V.deg (b + c • V.deg) (frees X R (Fin n) (-b)) := reg_sums T.regular
  have high {E : X.Rep R} (h : Reg V.deg (b + c • V.deg) E) : Reg V.deg g E := h.add r (by rw [← e]; module)
  replace reg := high (reg.add (r + c))
  have key : (act P (frees X R (Fin n) (-b)) b g (.of fun i => (d i).1)).range = (Q.both _ P).ker := by
    refine le_antisymm (range_le fun i y h => funext fun p => ?_) <| (isInduced_rows P).ker_le (IsInduced.self _).induces.compLeft.induced
      (.pi fun p => .proj p.2 ∘ₗ Q.wild ∘ₗ .proj p.1) (fun z => funext fun p => ?_) fun z h => ?_
    · rw [act_single i h]; exact (Q.both_row P _ h p).trans (by simp [LinearMap.mem_ker.1 (z i)])
    · rw [rows_apply, map_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ => Q.both_row P (z i) (single_mem i (add_neg_cancel b)) p,
        Fintype.sum_eq_single p.1 fun i n => by simp [n.symm]]
      have := Q.wild_mul X.one_mem (z p.1) p.2
      rw [show Rep.mulPart _ _ _ _ _ (z p.1) = z p.1 from Rep.Part.ext (one_smul ..)] at this
      exact .trans (by simp [Algebra.TensorProduct.one_def]) (congrArg P.left this.symm)
    · rw [rows_apply]
      exact sum_mem fun i _ => gen _ b (z i) (funext fun q => congrFun h (i, q)) _ (single_mem i (add_neg_cancel b))
  have image : (act P E b g (.of fun i => (d i).1)).range = (Q.both _ P).ker.map (up κ P g (evHom o)) := by
    rw [← key, ← LinearMap.range_comp, ← act_up, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (up_surjective (onto 0 _ (by simp))))]
  have h₁ := sub (𝟙 _) injective_id free
  have h₂ := sub (Rep.fromKer _) Subtype.val_injective ker
  have h₃ := realModuleDim_inf_ker_add_map (Q.both _ P) (up κ P g (evHom o)).ker
  rw [linearMapRealRank, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (up_surjective (f := 𝟙 _) fun y => ⟨y, rfl⟩)), ← linearMapRealRank] at h₁
  rw [linearMapRealRank_comp, ← (up_exact _).linearMap_ker_eq] at h₂
  rw [inf_comm] at h₃
  have : linearMapRealRank (up κ P g (evHom o)) = Fintype.card κ * E.chi g := (linearMapRealRank_of_surjective (up_surjective (onto _ _ e))).trans (reg.realDim_up_eq_card_mul_chi P)
  rw [linearMapRealRank, image]
  linarith [realModuleDim_inf_ker_add_map (up κ P g (evHom o)) (Q.both _ P).ker, realDim_ker_add_lrank (Q.both (Fin n) P), realDim_ker_add_lrank (up κ P g (evHom o)),
    add short ((high ker).add c) ((high free).add c) (reg.add c)]

end Quiver

end GaussianCohomology.Lift.Sections
