import Gln.GaussianModel.Cohomology.Lifting.Sections.FreeCovers

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety TensorProduct Function
open scoped Matrix

variable {k : Type} [Field k] {X Y : Variety k} {R S N ι κ : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N] [Fintype ι] [Fintype κ]
  (P : Pairing k S R N) {g g' δ : X.G} {d : Matrix κ ι (X.A ⊗[k] S)} {M : X.Rep S} {x : ι → M}

theorem exists_cokernel {mem : ∀ j i, d j i ∈ X.O.timesDeg S δ} (h : Presents M x (.ofRows g d mem)) (e : δ + g' = g) (E : X.Rep R) :
    ∃ π : (ι → Up P E g) →ₗ[N] (P.product M E).Part 0, Surjective π ∧ π.ker = (act P E g' g d).range := by
  classical
  obtain ⟨u, c⟩ : ∃ u, Rep.IsMap P.both (M.outer E) (P.product M E) u := ⟨_, Rep.isMap ..⟩
  generalize P.product M E = G at u c ⊢
  have both (s r) (m : M) (y : E) : (M.outer E).act (s ⊗ₜ r) (m ⊗ₜ y) = M.act s m ⊗ₜ E.act r y := congr($(M.actOuter_tmul E s r) (m ⊗ₜ y))
  have smul (s r) (m : M) (y : E) : G.component 0 (u (M.act s m ⊗ₜ E.act r y)) = (P.left s * P.right r) • G.component 0 (u (m ⊗ₜ y)) := by
    rw [← both, c.act, ← map_smul]; rfl
  let π : (ι → Up P E g) →ₗ[N] G.Part 0 := LinearMap.lsum N _ ℕ fun i => Induced.lift
    ⟨⟨fun y => G.component 0 (u (x i ⊗ₜ y.1)), by simp [tmul_add]⟩, fun r y => by simpa using smul 1 r (x i) y.1⟩
  have single (i) (y : E) : π (Pi.single i (toUp P E g y)) = G.component 0 (u (x i ⊗ₜ y)) := by
    refine (LinearMap.lsum_piSingle ..).trans ((Induced.lift_of ..).trans (?_ : G.component 0 (u (x i ⊗ₜ E.proj g y)) = _))
    refine E.toMod.induction (fun a y m => ?_) (by simp +contextual [tmul_add]) y
    obtain rfl | n := eq_or_ne a g
    · rw [E.proj_of_mem m]
    · exact Rep.Part.ext (by simp [E.proj_of_ne m n, G.proj_of_ne (u.map_mem (Mod.tmul_mem _ _ (h.mem i) m rfl)) (neg_add_eq_zero.not.2 n.symm)])
  have value (z y) : π (row P E g z y) = G.component 0 (u (ev M x z ⊗ₜ y)) := by
    rw [← Finset.univ_sum_single (row P E g z y), ev_apply, sum_tmul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold row
    refine (z i).inductionOn (fun a s => ?_) (by simp +contextual [Pi.single_add, add_tmul])
    rw [mul_tmul, Pi.single_smul', map_smul, single, scal_tmul, smul_tmul]
    simpa only [map_one, mul_one, Module.End.one_apply] using (smul s 1 (x i) (a • y)).symm
  let K := (act P E g' g d).range
  obtain ⟨β, b⟩ : ∃ β : M → E → _ ⧸ K, ∀ z y, β (ev M x z) y = K.mkQ (row P E g z y) := ⟨fun m y => K.mkQ (row P E g (surjInv h.onto m) y), fun z y => by
    obtain ⟨v, w⟩ := (range_vecMulLinear d).ge (h.ker (surjInv h.onto (ev M x z) - z) (by simp [surjInv_eq h.onto]))
    exact (Submodule.Quotient.eq K).2 ⟨row P E g' v y, (act_row mem e v).trans ((congrArg (row P E g · y) w).trans (funext (by simp [row])))⟩⟩
  let v : M ⊗[X.A] E →+ _ ⧸ K := liftAddHom (.mk' (fun m => .mk' (β m) (h.onto.forall (p := fun m => ∀ y y', β m (y + y') = β m y + β m y').2
    (fun z _ _ => by rw [b, b, b, ← map_add]; exact congrArg _ (funext fun _ => map_add ..)) m))
    (h.onto.forall₂.2 fun z z' => AddMonoidHom.ext fun y => show β _ y = β _ y + β _ y by rw [← map_add, b, b, b, ← map_add]; exact congrArg _ (funext (by simp [row]))))
    fun a => h.onto.forall.2 fun z y => show β _ _ = β _ _ by rw [← map_smul, b, b]; exact congrArg _ (funext fun _ => smul_mul ..)
  replace b (z y) : v (ev M x z ⊗ₜ y) = K.mkQ (row P E g z y) := b z y
  clear_value v
  let _ : Module (S ⊗[k] R) (M.outer E) := .compHom _ (M.outer E).act.toRingHom
  obtain ⟨w, f⟩ := c.induces.exists_lift v v.map_add fun t y => by
    change v ((M.outer E).act t y) = P.both t • v y
    refine t.inductionOn (fun s r => y.inductionOn (h.onto.forall.2 fun z y => ?_) fun _ _ p q => by simp only [map_add, p, q, smul_add])
      fun _ _ p q => by simp only [map_add, LinearMap.add_apply, p, q, add_smul]
    rw [both, show M.act s (ev M x z) = ev M x ((1 : X.A) ⊗ₜ[k] s • z) by simp [ev_smul], b, b, ← map_smul]
    exact congrArg _ (funext fun i => by simp [row, mul_coeff, mul_act, smul_smul, (P.commute s r).eq])
  refine ⟨π, fun y => ?_, le_antisymm (fun y z => ?_) (range_le fun j y m => by simp [act_single j m, value, h.holds _ ⟨j, rfl⟩])⟩
  · rw [show y = G.component 0 y.1 from Rep.Part.ext (G.proj_of_mem y.2).symm]
    refine c.induces.induction (p := (· ∈ π.range.comap (G.component 0))) (fun y => ?_) (fun n _ => Submodule.smul_mem _ n) (fun _ _ => add_mem) y.1
    exact y.inductionOn (h.onto.forall.2 fun z y => ⟨_, value z y⟩) fun _ _ => by rw [map_add]; exact add_mem
  have : K.mkQ = w ∘ₗ ⟨⟨Rep.Part.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ π := Up.ext fun i y m => by
    change _ = w (π _).1
    rw [single, Rep.val_component, G.proj_of_mem (u.map_mem (Mod.tmul_mem _ _ (h.mem i) m (neg_add_cancel g))), f, show x i = ev M x (Pi.single i 1) by simp, b]
    exact congrArg _ (funext fun j => by by_cases j = i <;> simp [row, *, Algebra.TensorProduct.one_def])
  exact (Submodule.Quotient.mk_eq_zero K).1 (congr($this y).trans ((congrArg (w ·.1) z).trans (map_zero w)))

theorem linearMapRealRank_push [Norm N] [Neumann N] (mem : ∀ j i, d j i ∈ X.O.timesDeg S δ) (e : δ + g' = g) (f : Map Y X) [f.Linear] (E : Y.Rep R) :
    linearMapRealRank (act P E (f.deg g') (f.deg g) (d.map (Arrow.of f (.id k S)).ring)) = linearMapRealRank (act P (E.push f) g' g d) := by
  classical
  let c a := Balanced.congr (rightAction (P.right : R →+* N)) (E.pushPart f a)
  have key {a y} (m : y ∈ (E.push f).deg a) : c a (toUp P (E.push f) a y) = toUp P E _ (f.fromPush _ y) := by
    rw [← of_eq_toUp P (E.push f) a ⟨y, m⟩]; exact (Induced.map_of ..).trans (of_eq_toUp ..)
  have : act P E (f.deg g') (f.deg g) (d.map (Arrow.of f (.id k S)).ring) ∘ₗ (LinearEquiv.piCongrRight fun _ => c g').toLinearMap =
      (LinearEquiv.piCongrRight fun _ => c g).toLinearMap ∘ₗ act P (E.push f) g' g d := Up.ext fun j y m => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_single j m, show (LinearEquiv.piCongrRight fun _ => c g').toLinearMap (Pi.single j _) = _ from
      funext (Pi.apply_single (fun _ => c g') (fun _ => map_zero _) j _), key m, act_single j (f.fromPush_mem m)]
    refine funext fun i => (?_ : mul P E _ ((Arrow.of f (.id k S)).ring (d j i)) _ = c g (mul P (E.push f) g (d j i) y))
    refine Mod.times_induction (mem j i) (fun a l s => ?_) (by simp +contextual)
    rw [Arrow.ring_tmul, mul_tmul, mul_tmul, (c g).map_smul, key ((E.push f).smul_mem' l m e), (f.fromPush _).map_smulₛₗ]; rfl
  rw [linearMapRealRank, ← LinearEquiv.range_comp (.piCongrRight fun _ => c g'), this, LinearMap.range_comp]
  exact (realModuleDim_congr ((LinearEquiv.piCongrRight fun _ => c g).submoduleMap _)).symm

end GaussianCohomology.Lift.Sections
