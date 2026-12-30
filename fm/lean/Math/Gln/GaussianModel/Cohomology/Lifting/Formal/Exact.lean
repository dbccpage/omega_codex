import Gln.GaussianModel.Cohomology.Lifting.LargeDegrees
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Chern

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter ClassSpace
variable {k K R S N F ι κ : Type} [Field k] [Field K] [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N] [Ring F] [Algebra K F] [Fintype ι] [Fintype κ]
  {X V : Variety k} {A B C : X.Rep R}

variable (A B C) in
def RightExact : Prop := ∃ (u : A ⟶ B) (v : B ⟶ C), Exact u.mod.hom v.mod.hom ∧ Surjective v.mod.hom

namespace RightExact

theorem pull (f : Map V X) [f.Linear] : RightExact A B C → RightExact (A.pull f) (B.pull f) (C.pull f) := fun ⟨u, v, e, s⟩ =>
  ⟨Rep.pullMap u f, Rep.pullMap v f, f.pullLin_exact e s, f.pullLin_surjective s⟩

theorem map (φ : R →ₐ[k] N) : RightExact A B C → RightExact (A.map φ) (B.map φ) (C.map φ) := fun ⟨u, v, e, s⟩ =>
  let ⟨u', a⟩ := (A.isMap φ).exists_hom (B.isMap φ) u; let ⟨v', b⟩ := (B.isMap φ).exists_hom (C.isMap φ) v
  have i (E : X.Rep R) := (E.isMap φ).induces.induced
  ⟨u', v', IsInduced.right_exact (f := u.lin) (g := v.lin) (f' := u'.lin) (g' := v'.lin) (i A) (i B) (i C) a b e s, (i B).surjective (i C) (f := v.lin) (f' := v'.lin) b s⟩

theorem left (Q : Pairing k R S N) (E : X.Rep S) : RightExact A B C → RightExact (Q.product A E) (Q.product B E) (Q.product C E) := fun ⟨u, v, e, s⟩ =>
  map _ ⟨Rep.outerMap u (𝟙 E), Rep.outerMap v (𝟙 E), rTensor_exact E e s, LinearMap.rTensor_surjective E s⟩

theorem right (Q : Pairing k S R N) (E : X.Rep S) : RightExact A B C → RightExact (Q.product E A) (Q.product E B) (Q.product E C) := fun ⟨u, v, e, s⟩ =>
  map _ ⟨Rep.outerMap (𝟙 E) u, Rep.outerMap (𝟙 E) v, lTensor_exact E e s, LinearMap.lTensor_surjective E s⟩

end RightExact

theorem ev_frees {a : X.G} (x : κ → ι → X.A ⊗[k] R) (r) : ev (frees X R ι a) x r = ∑ i, r i • x i :=
  Finset.sum_congr rfl fun i _ => (r i).inductionOn (fun f l => by rw [scal_tmul, act_frees, tmul_eq_smul_one_tmul f l]; exact (smul_assoc ..).symm)
    fun _ _ p q => by rw [map_add, add_smul, ← p, ← q]; rfl

theorem ev_basis [DecidableEq ι] {a : X.G} (r) : ev (frees X R ι a) (fun i => (Pi.single i 1 : ι → X.A ⊗[k] R)) r = r :=
  (ev_frees ..).trans (funext fun _ => by simp [Pi.single_apply])

theorem basis_mem [DecidableEq ι] (a : X.G) (i : ι) : (Pi.single i 1 : ι → X.A ⊗[k] R) ∈ (frees X R ι a).deg (-a) := mem_frees.2 fun j => by
  rw [neg_add_cancel, Pi.single_apply]; split; exacts [Mod.tmul_mem_times (M := X.O) X.one_mem 1, zero_mem _]

theorem Presents.exists_bijective {x : ι → A} {y p} (h : Presents A x p) (h' : Presents B y p) : ∃ u : A ⟶ B, Bijective u.mod.hom :=
  let ⟨u, e⟩ := h.exists_hom h'.mem h'.holds
  ⟨u, (injective_iff_map_eq_zero _).2 (h.onto.forall.2 fun r z => h.holds.span (h'.ker r (e r ▸ z))), h'.onto.forall.2 fun r => ⟨_, e r⟩⟩

variable (R ι X) in
@[simps] def Pres.free (a : X.G) : Pres X R ι := ⟨a, ∅, nofun⟩

theorem Presents.pi [DecidableEq ι] {y : κ → A} {q} (h : Presents A y q) (a : X.G) :
    Presents (.pi fun _ : ι => A.twist a) (fun z => Pi.single z.1 (y z.2)) ((Pres.free R ι X a).box q) := by
  let P := Rep.pi fun _ : ι => A.twist a
  let B := (Pres.free R ι X a).box q
  let s (i : ι) : A.twist a ⟶ P := Rep.piLift (Pi.single i (𝟙 _))
  have e (i m) : s i m = Pi.single (M := fun _ => A) i m := funext fun j => show (Pi.single (M := fun _ => A.twist a ⟶ A.twist a) i (𝟙 _) j) m = _ by
    obtain rfl | n := eq_or_ne j i <;> simp [*]
  have hev (i r) : ev P (fun j => Pi.single i (y j)) r = s i (ev (A.twist a) y r) := by rw [hom_ev]; simp only [e]
  choose u eq using fun i => (h.twist a).exists_hom (y := fun j => B.gen (i, j)) (fun _ => add_comm a q.deg ▸ B.presents.mem _) ((Pres.holds_box.1 B.presents.holds).2 i)
  refine .of_linear (fun z => e .. ▸ (s z.1).mod.map_mem (add_comm q.deg a ▸ (h.twist a).mem z.2 :)) (Pres.holds_box.2 ⟨nofun, fun i r m => ?_⟩)
    (fun x => ?_) (∑ i, (u i).mod.hom ∘ₗ .proj i) fun z l => ?_
  · rw [hev, (h.twist a).holds r m, map_zero]
  · choose r c using fun i => (h.twist a).onto (x i)
    exact ⟨uncurry r, (Fintype.sum_prod_type _).trans ((Finset.sum_congr rfl fun i _ => (hev i (r i)).trans (by rw [c, e])).trans (Finset.univ_sum_single x))⟩
  classical
  rw [← e, ← (s z.1).comm, e, LinearMap.sum_apply, Fintype.sum_eq_single z.1 fun i n => by simp [n]]
  have := eq z.1 (Pi.single z.2 (1 ⊗ₜ l))
  rw [ev_single, ev_single, scal_tmul, scal_tmul, one_smul, one_smul] at this
  simpa using this

variable [Norm R] [Neumann R] [Norm F] [Neumann F]

theorem eq_of_ray {X : Variety k} {Y : Variety K} [X.Projective] [Y.Projective] (μ : ClassSpace Y F →L[ℝ] ℝ) (ν : ClassSpace X R →L[ℝ] ℝ) {x : ClassSpace X R} {y : ClassSpace Y F} {g h}
    (e : ∀ᶠ n : ℕ in atTop, μ (twist (n • h) y) = ν (twist (n • g) x)) : μ y = ν x := by
  have diff {k R : Type} [Field k] [Ring R] [Norm R] [Neumann R] [Algebra k R] {X : Variety k} [X.Projective] (ν : ClassSpace X R →L[ℝ] ℝ) (x : ClassSpace X R) (g) :
      ∀ᶠ d in atTop, (fun f n => f n - f (n + 1))^[d] (fun n : ℕ => ν (twist (n • g) x)) = 0 := by
    have pow d : (fun f n => f n - f (n + 1))^[d] (fun n : ℕ => ν (twist (n • g) x)) = fun n : ℕ => ν (twist (n • g) (((1 - twist g : ClassSpace X R →L[ℝ] _) ^ d) x)) := by
      induction d with
      | zero => rfl
      | succ d h => rw [iterate_succ_apply', h, pow_succ']; simp [add_smul]
    exact (eventually_gt_atTop X.dim).mono fun d l => by simp [pow, one_sub_twist_pow, l, Pi.zero_def]
  obtain ⟨d, p, q⟩ := ((diff μ y h).and (diff ν x g)).exists
  suffices ∀ u v : ℕ → ℝ, (∀ᶠ n in atTop, u n = v n) → (fun f n => f n - f (n + 1))^[d] u = (fun f n => f n - f (n + 1))^[d] v → u = v by
    simpa using congrFun (this _ _ e (p.trans q.symm)) 0
  clear p q
  induction d with
  | zero => exact fun _ _ _ => id
  | succ d ih =>
    intro u v e z
    have := congrFun (ih _ _ ((e.and ((tendsto_add_atTop_nat 1).eventually e)).mono fun _ h => congrArg₂ _ h.1 h.2) z)
    funext n
    obtain ⟨m, l, e⟩ := ((eventually_ge_atTop n).and e).exists
    exact Nat.decreasingInduction (fun i _ h => by linarith [this i]) e l (motive := fun n _ => u n = v n)

variable [X.Projective]

theorem Presents.eventually_good {x : ι → A} {p} (h : Presents A x p) (s : A.IsSheaf) (a : X.G) : ∀ᶠ n : ℕ in atTop,
    Bijective (A.toH.part (a + n • X.pol)) ∧ rdim R (A.Part (a + n • X.pol)) = chi (ClassSpace.twist (a + n • X.pol) A.cl) := by
  filter_upwards [h.eventually_injective s _ X.polarises_pol a, eventually_surjective s _ X.polarises_pol a, s.eventually X.ample_pol a] with n i o r
  have b : Bijective _ := ⟨i, fun c => Rep.mem_range_part.2 (o _ c.2)⟩
  exact ⟨b, by rw [chi_twist_cl s, r.fine.chi]; exact realModuleDim_congr (.ofBijective _ b)⟩

theorem RightExact.short (h : RightExact A B C) {a : X.G} (e : ∀ᶠ n : ℕ in atTop, Rep.Space R (A.Part (a + n • X.pol)) ∧ Module.Finite R (B.Part (a + n • X.pol)) ∧
    rdim R (B.Part (a + n • X.pol)) = rdim R (A.Part (a + n • X.pol)) + rdim R (C.Part (a + n • X.pol))) : A.Short B C := by
  obtain ⟨u, v, ex, s⟩ := h
  obtain ⟨m, e⟩ := eventually_atTop.1 e
  refine .of_ray (g := a + m • X.pol) u v X.ample_pol fun n => ⟨?_, Rep.part_exact ex _, Rep.part_surjective s _⟩
  rw [add_assoc, ← add_smul]
  obtain ⟨⟨_, _⟩, _, e⟩ := e (m + n) le_self_add
  generalize a + (m + n) • X.pol = g at *
  refine LinearMap.ker_eq_bot.1 (eq_bot_of_null ?_)
  rw [moduleDim_eq_realDim, ENNReal.ofReal_eq_zero]
  linarith [linearMapRealRank_add_of_exact (Rep.part_exact ex g), realDim_ker_add_lrank (u.part g),
    show linearMapRealRank (v.part g) = _ from realModuleDim_congr (.ofTop _ (LinearMap.range_eq_top.2 (Rep.part_surjective s g)))]

variable (X R) in
theorem exists_norm_le_chi (g : X.G) : ∃ a, ∃ C ≥ (0 : ℝ), ∀ E : X.Rep R, E.RegularFrom X.pol g → ‖E.cl‖ ≤ C * chi (twist a E.cl) := by
  obtain ⟨C, _, norm⟩ := exists_norm_cl_le X.ample_pol g
  obtain ⟨n, D, _, size⟩ := (Rep.eventually_size_le X.ample_pol g).exists
  exact ⟨g + n • X.pol, C * D, by positivity, fun E r => by grw [norm R E r, size R E r, chi_twist_cl (r.isSheaf X.ample_pol), (r n).chi, mul_assoc]⟩

theorem RightExact.cl (h : RightExact A B C) (a : A.IsSheaf) (b : B.IsSheaf) (c : C.IsSheaf)
    (e : ∀ g, chi (twist g B.cl) = chi (twist g A.cl) + chi (twist g C.cl)) : B.cl = A.cl + C.cl := by
  obtain ⟨u, v, ex, s⟩ := h
  have p := Rep.Short.of_exact (Rep.fromImage u) v Subtype.val_injective (fun x => (ex x).trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩) s
  have q := Rep.Short.of_exact (Rep.fromKer (Rep.toImage u)) (Rep.toImage u) Subtype.val_injective (LinearMap.exact_subtype_ker_map _) u.mod.hom.surjective_rangeRestrict
  have i := p.isSheaf₁ b c
  obtain ⟨n, r⟩ := ((q.isSheaf₁ a i).eventually X.ample_pol 0).exists
  obtain ⟨g, _, -, le⟩ := exists_norm_le_chi R X (0 + n • X.pol)
  replace le := le _ r
  rw [p.cl i c, q.cl (q.isSheaf₁ a i) i] at e ⊢
  rw [show chi (twist g (Rep.ker (Rep.toImage u)).cl) = 0 by have := e g; simp only [map_add] at this; linarith, mul_zero] at le
  rw [norm_le_zero_iff.1 le, zero_add]

theorem exists_norm_le_of_frees (X : Variety k) [X.Projective] (n : ℕ → ℕ) (g : ℕ → X.G) : ∃ C : ℝ, ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (G : ℕ → X.Rep R),
    (∀ j, (G (j + 1)).Short (frees X R (Fin (n j)) (g j)) (G j)) → ‖(G 0).cl‖ ≤ C := by
  obtain ⟨a, good⟩ := eventually_atTop.1 ((eventually_all_finset (.range (X.width + 1))).2 fun j _ => X.polarises_pol.eventually_good X.O (g j))
  obtain ⟨C, _, norm⟩ := exists_norm_cl_le X.ample_pol (a • X.pol)
  obtain ⟨b, D, _, size⟩ := (Rep.eventually_size_le X.ample_pol (a • X.pol)).exists
  refine ⟨C * (D * (n 0 * X.O.h 0 (a • X.pol + b • X.pol + g 0))), fun R _ _ _ _ G s => ?_⟩
  have fine (m j : ℕ) (l : j ≤ X.width) : (X.O.times R R).Fine (a • X.pol + m • X.pol + g j) :=
    Rep.fine_times R .of_finite (by rw [← add_smul, add_comm]; exact (good (a + m) (by omega) j (by simpa)).higher)
  have sheaf := Rep.isSheaf_of_resolution s fun _ => isSheaf_frees ..
  have reg (i) (l : i ≤ 1) : (G i).RegularFrom X.pol (a • X.pol) := fun m => Rep.fine_of_resolution (K := fun j => G (i + j)) (fun j => s (i + j)) (fun _ => isSheaf_frees ..)
    fun j _ => .pi fun _ => Rep.fine_twist.2 (fine m _ (by omega))
  have e := congr(chi (twist (a • X.pol + b • X.pol) $((s 0).cl (sheaf _) (sheaf _))))
  rw [cl_frees, map_smul, map_smul, twist_twist, map_add, map_add, chi_twist_cl (sheaf _), chi_twist_cl (sheaf _), (reg 0 zero_le_one b).chi, (reg 1 le_rfl b).chi,
    show (1 : ClassSpace X R) = (X.O.times R R).cl from rfl, chi_twist_cl (Rep.isSheaf_times R .of_finite), (fine b 0 (by omega)).chi, Rep.dimH_times R .of_finite] at e
  grw [norm R _ (reg 0 zero_le_one), size R _ (reg 0 zero_le_one)]
  gcongr
  simp only [Fintype.card_fin, realDim_self, mul_one, smul_eq_mul] at e
  exact e ▸ le_add_of_nonneg_left realModuleDim_nonneg

end GaussianCohomology.Lift
