import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LinearInvolution

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties GaussianVarieties.Fibre GaussianVarieties.Fibre.Generic GaussianVarieties.Contract GaussianVarieties.Weil Module Finsupp CategoryTheory MonoidalCategory
open CartesianMonoidalCategory hiding lift

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {P : Factor} {m : ℕ}

theorem finrank_image_le {V W : Obj} {g g' : V ⟶ W} {θ : W ⟶ W} (e : g ≫ θ = g') (sq : θ ≫ θ = 𝟙 W) (deg : ∀ a, θ.map.deg a = a) (n : ℕ) (a) :
    finrank Qbar (Class.formsIn (g'.map.imageIdeal ^ n) a) ≤ finrank Qbar (Class.formsIn (g.map.imageIdeal ^ n) a) := by
  subst e
  have inj : Function.Injective θ.map.ring := Function.LeftInverse.injective (g := θ.map.ring) fun x => congr(($sq).map.ring x)
  have le : (g ≫ θ).map.imageIdeal.map θ.map.ring ≤ g.map.imageIdeal := Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| by
    rintro _ ⟨⟨x, b, hb⟩, hx, rfl⟩
    exact (g.map.mem_imageIdeal (θ.map.map_mem hb)).2 hx
  refine LinearMap.finrank_le_finrank_of_injective (f := θ.map.alg.toLinearMap.restrict fun x hx => ⟨?_, ?_⟩) fun x y h => Subtype.ext (inj congr($h.1))
  · exact Ideal.pow_right_mono le n (Ideal.map_pow θ.map.ring _ n ▸ Ideal.mem_map_of_mem _ hx.1)
  · have := θ.map.map_mem hx.2
    rwa [deg] at this

structure IsPow (f : obj P ⟶ obj P) (g : Fibre.power P m ⟶ Fibre.power P m) : Prop where
  sq : g ≫ g = 𝟙 _
  deg (a) : g.map.deg a = a
  comm (k) : g ≫ proj P k = proj P k ≫ f

theorem exists_isPow {M} {f : obj P ⟶ obj P} (s : Stable P M) (l : IsLin (obj P).e M f.map) (m : ℕ) :
    ∃ g : Fibre.power P m ⟶ Fibre.power P m, IsPow f g ∧ IsLin (Fibre.power P m).e M g.map := by
  obtain ⟨ex, un, one, mul⟩ := s_lin Qbar (Fin m) _ P (Fibre.power P m).e
  obtain ⟨β, h⟩ := ex M s
  have := h.linear
  refine ⟨{ map := β, moderate := Variety.Map.moderate_of_moving _ fun _ => rfl }, ⟨Hom.ext (un 1 _ _ (s.sq ▸ mul _ _ _ _ h h) one), h.deg, fun k => Hom.ext ?_⟩, h⟩
  refine (obj P).e.hom_ext (fun v => ?_) fun i => (h.deg _).trans (congrArg (proj P k).map.deg (l.deg _).symm)
  have b (a) := (isBlock_proj P k).val () a a rfl
  refine (congrArg β.ring (b v.2)).trans ((h.val k v.2).trans (.symm ((congrArg (proj P k).map.alg (l.val () v.2)).trans ?_)))
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (b a)

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {f : obj P ⟶ obj P} {g : Fibre.power P m ⟶ Fibre.power P m}

theorem tendsto_dim (g : Fibre.power P m ⟶ Fibre.power P m) {c : ℝ} (o : 0 < c) : ∀ᶠ d : ℕ in atTop, Tendsto (fun i => finrank Qbar
    (Class.formsIn (X := (square P m).var) ((CartesianMonoidalCategory.lift (𝟙 _) g).map.imageIdeal ^ ⌈c * γ.n i⌉₊) fun _ => (d * γ.n i : ℕ)) / (square P m).S.volAt (γ.n i)) γ.filter
      (𝓝 (γ.dim (α := Unit) ((·, 1) '' marks g c) d)) := by
  obtain ⟨cyc, cl⟩ := cl_marks γ g c o
  obtain ⟨w, good⟩ := Weil.exists_good (X := square P m) (CartesianMonoidalCategory.lift (𝟙 _) g).map.imageIdeal c
  filter_upwards [eventually_ge_atTop w, (Class.tendsto_const_atTop.comp tendsto_natCast_atTop_atTop).eventually (cyc.eventually_dim (square P m).var)] with d lt k
  rw [show γ.dim _ d = _ from k, cl]
  refine ((γ.limCl_twist (X := (square P m).var) (g := fun i _ => (d * γ.n i : ℕ)) ?_).mul (lim_power _ γ c)).chi.congr fun i => congrArg (· / _) ?_
  · rintro (j | j) <;> simp [(γ.pos _).ne', Blocks.round]
  · rw [← ClassSpace.twist_eq_mul]
    exact chi_ideal (good c le_rfl _ (γ.pos i) _ fun _ => Nat.cast_le.2 (Nat.mul_le_mul_right _ lt))

theorem eventually_dim_eq (h : IsPow f g) {c : ℝ} (o : 0 < c) : ∀ᶠ d : ℕ in atTop,
    γ.dim (α := Unit) ((·, 1) '' marks g c) d = γ.dim (α := Unit) ((·, 1) '' marks (𝟙 (Fibre.power P m)) c) d := by
  let θ : square P m ⟶ square P m := CartesianMonoidalCategory.lift (fst ..) (snd .. ≫ g)
  have sq : θ ≫ θ = 𝟙 _ := by ext <;> simp [θ, h.sq]
  have deg (a) : θ.map.deg a = a := show ((a.1, 0) + (0, g.map.deg a.2) : _ × _) = a by simp [h.deg]
  have a : CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ θ = CartesianMonoidalCategory.lift (𝟙 _) g := by ext <;> simp [θ]
  have b : CartesianMonoidalCategory.lift (𝟙 _) g ≫ θ = CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) := by ext <;> simp [θ, h.sq]
  filter_upwards [tendsto_dim γ g o, tendsto_dim γ (𝟙 (Fibre.power P m)) o] with d x y
  exact tendsto_nhds_unique x (y.congr fun i => congrArg (fun n : ℕ => (n / _ : ℝ)) (le_antisymm (finrank_image_le b sq deg ..) (finrank_image_le a sq deg ..)))

variable [IsHard (lin F)] [AlgClosed F] {γ} [γ.HasModels] {τ : Qbar ≃+* Qbar} {q : ℕ} {φ : F →ₒ[Qbar] F} (h : γ.IsSymmetry τ q φ) (const : ∀ x, φ (γ.const x) = γ.const x)
  (c : Equiv.Perm (Fin m) → ℝ)

open Super in
theorem pairing_graph (k : IsPow f g) : pairing P h const c (Λ.push (CartesianMonoidalCategory.lift (𝟙 (Fibre.power P m)) g).map 1) =
    ∑ σ, c σ * (Young.cyc (fun n => H.str (((H.pull f).toLinearMap * ((symmetry h const).onH (X := obj P)).toLinearMap) ^ n)) σ).re := by
  refine (congrArg (fun x => (H.chi x).re) (commute_toH γ ..).eq.symm).trans ?_
  rw [chi_push_mul, map_one (toH γ), one_mul, ← H.of_pull, ← Equiv.sum_comp (.inv _)]
  generalize e : (H.kernel ((symmetry h const).onH (X := obj P)).toLinearMap).even = ψ
  have a : H.app (.of ψ) = ((symmetry h const).onH (X := obj P)).toLinearMap := by
    rw [← e, H.of_kernel (f := ((symmetry h const).onH (X := obj P)).toLinearMap) fun _ => (Symmetry.onH_par ..).symm, H.app_kernel]
  have b : H.app (.of ((super γ).pull (CartesianMonoidalCategory.lift (fst .. ≫ f) (snd ..)) ψ)) = (H.pull f).toLinearMap * ((symmetry h const).onH (X := obj P)).toLinearMap := by
    ext1 y
    rw [← a, Module.End.mul_apply, H.app_apply, H.app_apply, H.of_pull]
    erw [H.pull_int]
    simp
  have := chi_prod ((super γ).pull (CartesianMonoidalCategory.lift (fst .. ≫ f) (snd ..)) ψ) ((normal_scaled γ).super (scaledCurve γ)) (isPower_proj P (m := m)) (by simp)
  rw [b] at this
  have inv (x : ℕ → ℂ) (σ : Equiv.Perm (Fin m)) : Young.cyc x (Equiv.inv _ σ) = Young.cyc x σ := by simp [Young.cyc_eq]
  simp only [inv, ← this]
  simp [H.chi, immanant, -Complex.coe_smul, k.comm]

end GeneralLinearForms.Link.VarietiesAutomorphy
