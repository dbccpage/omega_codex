import Gln.GaussianModel.Cohomology.Window.ExternalProduct
import Gln.GaussianModel.Cohomology.Rank.Spaces
import Gln.GaussianModel.Cohomology.Rank.Tensor

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function Filter Topology
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {B F R N : Type} [Ring B] [Algebra k B] [Ring F] [Algebra k F] [Ring R] [Algebra k R] [Ring N] [Algebra k N]

abbrev WindowAlgebraModule.scaled (V : WindowAlgebraModule k R B) (P : Pairing k F R N) (U : Type) [AddCommGroup U] [Module F U] : WindowAlgebraModule k N B :=
  letI : Module k (P.Tensor U V) := .compHom _ (algebraMap k N)
  haveI : IsScalarTower k N (P.Tensor U V) := .of_algebraMap_smul fun _ _ => rfl
  { carrier := P.Tensor U V
    act := ⟨⟨fun b => P.tensorMap₂ .id (V.act b), fun _ _ => by ext; simp⟩, fun c b => Pairing.hom_ext fun u v => by
      change _ = algebraMap k N c • P.tensorMap₂ .id (V.act b) (P.tmul u v)
      rw [P.tensorMap_tmul_pairing, P.tensorMap_tmul_pairing, ← P.right.commutes, ← P.tmul_smul, algebraMap_smul, V.act.map_smul]; rfl⟩
    act_one v := LinearMap.congr_fun (show P.tensorMap₂ (.id : U →ₗ[F] U) (V.act 1) = .id by ext; simp) v
    act_mul a b v := LinearMap.congr_fun (show P.tensorMap₂ (.id : U →ₗ[F] U) (V.act (a * b)) = P.tensorMap₂ .id (V.act b) ∘ₗ P.tensorMap₂ .id (V.act a) by ext; simp [V.act_mul]) v }

variable [Norm F] [Neumann F] [Norm R] [Neumann R] [Norm N] [Neumann N]

theorem WindowAlgebraModule.exists_hull (V : ℕ → WindowAlgebraModule k R B) [∀ n, Module.Finite R (V n)] [∀ n, Module.Projective R (V n)] {r} (s : HasSum (fun n => rdim R (V n)) r) :
    ∃ (U : WindowAlgebraModule k R B) (_ : Module.Finite R U) (_ : Module.Projective R U), rdim R U ≤ r ∧ ∀ T : Finset ℕ, ∃ f, (pi fun i : T => V i).IsHom U f ∧ Injective f := by
  classical
  have ex (T : Finset ℕ) : ∃ ι : (∀ i : T, V i) →ₗ[R] Π₀ n, V n, ∀ v n, ι v n = if h : n ∈ T then v ⟨n, h⟩ else 0 :=
    ⟨DFinsupp.lmk (R := R) (M := fun n => V n) T, fun _ _ => rfl⟩
  choose ι val using ex
  have le : moduleLength R (Π₀ n, V n) ≤ .ofReal r := not_lt.1 fun l => by
    obtain ⟨A, fin, -, l⟩ := exists_subspace l
    obtain ⟨G, e⟩ := Module.Finite.iff_fg.1 fin
    have sub : A ≤ (ι (G.biUnion (·.support))).range := e.ge.trans <| Submodule.span_le.2 fun x h => ⟨fun i => x i, DFinsupp.ext fun i => by
      rw [val]; split_ifs with q
      exacts [rfl, by_contra fun n => q (Finset.mem_biUnion.2 ⟨x, h, DFinsupp.mem_support_iff.2 (Ne.symm n)⟩)]⟩
    rw [moduleDim_eq_realDim R A] at l
    refine l.not_ge (ENNReal.ofReal_le_ofReal ((realModuleDim_mono sub).trans ((linearMapRealRank_le_src (ι _)).trans ?_)))
    rw [realModuleDim_pi, Finset.sum_coe_sort _ fun n => rdim R (V n)]
    exact sum_le_hasSum _ (fun _ _ => realModuleDim_nonneg) s
  have : FinDim R (Π₀ n, V n) := ⟨(le.trans_lt ENNReal.ofReal_lt_top).ne⟩
  obtain ⟨U, _, _, fin, proj, f, ker, coker⟩ : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module R U) (_ : Module.Finite R U) (_ : Module.Projective R U)
      (f : (Π₀ n, V n) →ₗ[R] U), moduleLength R f.ker = 0 ∧ moduleLength R (U ⧸ f.range) = 0 := let ⟨U, h⟩ := exists_space R (Π₀ n, V n); ⟨U.obj, _, _, U.2.1, U.2.2, h⟩
  let _ : Module k U := .compHom _ (algebraMap k R)
  have : IsScalarTower k R U := .of_algebraMap_smul fun _ _ => rfl
  have ext {g g' : U →ₗ[R] U} (e : ∀ x, g (f x) = g' (f x)) : g = g' := LinearMap.ext fun v => sub_eq_zero.1 <|
    le_ker_of_null (f.range.liftQ (g - g') (by rintro _ ⟨x, rfl⟩; simp [e])) (A := ⊤) (le_bot_iff.1 ((moduleLength_submodule_le ⊤).trans coker.le))
      (show f.range.mkQ v ∈ ⊤ from trivial)
  have ex (b) : ∃ a : (Π₀ n, V n) →ₗ[R] Π₀ n, V n, ∀ x n, a x n = (V n).act b (x n) := ⟨DFinsupp.mapRange.linearMap fun n => (V n).act b, fun _ _ => rfl⟩
  choose a₀ e₀ using ex
  choose a e using fun b => (exists_extend f ker (f ∘ₗ a₀ b)).imp fun g (e : g ∘ₗ f = _) x => show g (f x) = f (a₀ b x) from LinearMap.congr_fun e x
  have add (b c) : a (b + c) = a b + a c := ext fun x => by rw [LinearMap.add_apply, e, e, e, ← map_add]; congr 1; ext; simp [e₀]
  have smul (c : k) (b) : a (c • b) = c • a b := ext fun x => by rw [LinearMap.smul_apply, e, e, ← f.map_smul_of_tower]; congr 1; ext; simp [e₀]
  have one : a 1 = .id := ext fun x => (e ..).trans (congrArg f (by ext; simp [e₀]))
  have mul (b c) : a (b * c) = a c ∘ₗ a b := ext fun x => by rw [LinearMap.comp_apply, e, e, e]; congr 1; ext; simp [e₀, act_mul]
  refine ⟨⟨U, ⟨⟨a, add⟩, smul⟩, LinearMap.congr_fun one, fun b c => LinearMap.congr_fun (mul b c)⟩, fin, proj, ?_, fun T => ⟨f ∘ₗ ι T, fun b v => ?_, ?_⟩⟩
  · change rdim R U ≤ r
    rw [← linearMapRealRank_add_coker f, realDim_eq_zero_of_moduleDim_eq_zero coker, add_zero]
    exact (linearMapRealRank_le_src f).trans (ENNReal.toReal_le_of_le_ofReal (s.nonneg fun _ => realModuleDim_nonneg) le)
  · refine .trans (congrArg f (DFinsupp.ext fun n => ?_)) (e b (ι T v)).symm
    rw [e₀, val, val]; split_ifs
    exacts [rfl, (map_zero _).symm]
  · refine (injective_iff_map_eq_zero _).2 fun v z => funext fun i => ?_
    have : ι T v i = 0 := le_ker_of_null (DFinsupp.lapply (R := R) (M := fun n => V n) i.1) ker (show ι T v ∈ f.ker from z)
    rwa [val, dite_eq_left i.2] at this

namespace Window

def AllRanks (R : Type) [Norm R] : Prop := ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ x : R, ‖x‖ = r

theorem AllRanks.map (h : AllRanks R) (φ : R →ₐ[k] N) : AllRanks N := fun r m => let ⟨x, e⟩ := h r m; ⟨φ x, (Neumann.norm_map φ x).trans e⟩

def Reach (W : Window X B) (r : ℝ) (x : ClassSpace X R) : Prop :=
  ∃ (V : WindowAlgebraModule k R B) (_ : Module.Finite R V) (_ : Module.Projective R V), W.test.Regular V ∧ rdim R V ≤ r ∧ W.clMod V = x

namespace Reach
variable {W : Window X B} {r s : ℝ} {x y : ClassSpace X R}

theorem mono (h : W.Reach r x) (l : r ≤ s) (e : x = y) : W.Reach s y := let ⟨V, f, p, a, b, c⟩ := h; ⟨V, f, p, a, b.trans l, c.trans e⟩

theorem sum {ι : Type} [Fintype ι] {r : ι → ℝ} {x : ι → ClassSpace X R} (h : ∀ i, W.Reach (r i) (x i)) : W.Reach (∑ i, r i) (∑ i, x i) := by
  choose V f p a b c using h
  exact ⟨.pi V, inferInstance, inferInstance, .pi a, (realModuleDim_pi (V ·)).trans_le (Finset.sum_le_sum fun i _ => b i), by simp only [clMod_pi a, c]⟩

theorem add (h : W.Reach r x) (h' : W.Reach s y) : W.Reach (r + s) (x + y) := by simpa using sum (W := W) (r := ![r, s]) (x := ![x, y]) (Fin.forall_fin_two.2 ⟨h, h'⟩)

theorem series {r : ℕ → ℝ} {x : ℕ → ClassSpace X R} (h : ∀ n, W.Reach (r n) (x n)) (hr : HasSum r s) (hx : HasSum x y) : W.Reach s y := by
  choose V fin proj reg le cl using h
  obtain ⟨d, hd⟩ := Summable.of_nonneg_of_le (fun _ => realModuleDim_nonneg) le hr.summable
  obtain ⟨U, fin', proj', l, e⟩ := WindowAlgebraModule.exists_hull V hd
  choose f hom inj using e
  have lim : Tendsto (fun T : Finset ℕ => rdim R (WindowAlgebraModule.pi fun i : T => V i)) atTop (𝓝 d) :=
    Tendsto.congr (fun T => ((realModuleDim_pi fun i : T => V i).trans (Finset.sum_coe_sort T fun n => rdim R (V n))).symm) hd
  have part (T : Finset ℕ) : W.test.Regular (.pi fun i : T => V i) := .pi fun i => reg i
  have rank : Fintype.card W.test.idx * d ≤ 2 * linearMapRealRank (U.mat W.test.mat) := le_of_tendsto' (lim.const_mul _) fun T => by
    have a := linearMapRealRank_add_of_exact (Test.regular_iff_exact.1 (part T))
    have b : linearMapRealRank ((WindowAlgebraModule.pi fun i : T => V i).mat W.test.mat) ≤ linearMapRealRank (U.mat W.test.mat) :=
      realDim_le_of_injective (((f T).compLeft W.test.idx).restrict (by rintro _ ⟨v, rfl⟩; exact ⟨_, (funext ((hom T).mat _ v)).symm⟩))
        fun _ _ e => Subtype.ext ((inj T).comp_left (congrArg Subtype.val e))
    rw [realModuleDim_pi fun _ : W.test.idx => _, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at a
    linarith
  have whole : W.test.Regular U := fun v z => (eq_of_le_of_realDim_le (A := (U.mat W.test.mat).range) (B := (U.mat W.test.mat).ker) (by rintro _ ⟨v, rfl⟩; exact W.test.mat_mat v) (by
    have a := realDim_ker_add_lrank (U.mat W.test.mat)
    rw [realModuleDim_pi fun _ : W.test.idx => _, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at a
    change _ ≤ linearMapRealRank (U.mat W.test.mat)
    linarith [mul_le_mul_of_nonneg_left l (Fintype.card W.test.idx).cast_nonneg])).ge z
  obtain ⟨C, pos, b⟩ := W.exists_norm_clMod_le
  refine ⟨U, fin', proj', whole, l.trans (hasSum_le le hd hr), tendsto_nhds_unique (l := atTop) (f := fun T : Finset ℕ => ∑ n ∈ T, x n) ?_ hx⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) (by simpa only [sub_self, mul_zero] using (lim.const_sub d).const_mul C))
  have s : WindowAlgebraModule.Short _ U (U.quot _ (hom T).range) (f T) (f T).range.mkQ := ⟨hom T, fun _ _ => rfl, inj T, (f T).exact_map_mkQ_range, Submodule.mkQ_surjective _⟩
  rw [clMod_add s (part T) whole, clMod_pi fun i : T => reg i, norm_sub_rev]
  simp only [cl, Finset.sum_coe_sort, add_sub_cancel_left]
  exact (b R _ (s.regular₃ (part T) whole)).trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.2 ((realDim_add_of_exact s.exact s.inj s.surj).ge.trans l)) pos)

theorem divide (h : W.Reach r x) (P : Pairing k F R N) (hF : AllRanks F) {m : ℕ} (pos : 0 < m) : W.Reach ((m : ℝ)⁻¹ * r) ((m : ℝ)⁻¹ • ClassSpace.map P.right x) := by
  obtain ⟨V, _, _, reg, le, rfl⟩ := h
  obtain ⟨e, he⟩ := hF (m : ℝ)⁻¹ ⟨by positivity, Nat.cast_inv_le_one m⟩
  obtain ⟨U, _, _, _, _, dim⟩ : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module F U) (_ : Module.Finite F U) (_ : Module.Projective F U), rdim F U = (m : ℝ)⁻¹ :=
    ⟨F ∙ e, _, _, inferInstance, inferInstance, (realDim_span_singleton e).trans he⟩
  obtain ⟨E⟩ := nonempty_equiv_of_realDim_eq (R := F) (M := F) (N := Fin m → U) (by simp [dim, pos.ne'])
  let j : V →ₛₗ[(P.right : R →+* N)] P.Tensor F V := ⟨(P.tmul (1 : F)).toAddHom, fun _ _ => P.tmul_smul ..⟩
  have val (u : F) (v : V) : P.tmul u v = P.left u • j v := (congrArg (P.tmul · v) (mul_one u)).symm.trans (P.smul_tmul u 1 v)
  have ind : IsInduced j := .of_universal (fun T _ _ f => ⟨P.lift (fun (u : F) v => P.left u • f v)
    ⟨by simp [add_smul], by simp, by simp [mul_smul], by simp [smul_smul, (P.commute _ _).eq]⟩, fun v => (P.lift_tmul ..).trans (by simp)⟩)
    fun f g e => Pairing.hom_ext fun u v => by rw [val, map_smul, map_smul, e]
  have hom (b v) : j (V.act b v) = (V.scaled P F).act b (j v) := (P.tensorMap_tmul_pairing .id (V.act b) (1 : F) v).symm
  let J : (W.test.idx → V) →ₛₗ[(P.right : R →+* N)] W.test.idx → P.Tensor F V :=
    ⟨⟨fun v i => j (v i), fun _ _ => funext fun _ => j.map_add ..⟩, fun _ _ => funext fun _ => j.map_smulₛₗ ..⟩
  have I : IsInduced J := .pi (fun _ => ind) fun _ _ => rfl
  have mat (v) : (V.scaled P F).mat W.test.mat (J v) = J (V.mat W.test.mat v) := funext fun i =>
    ((V.scaled P F).mat_apply _ _ i).trans ((congrArg j (V.mat_apply W.test.mat v i)).trans ((map_sum j ..).trans (Finset.sum_congr rfl fun _ _ => hom ..))).symm
  have big : W.test.Regular (V.scaled P F) := Test.regular_iff_exact.2 (I.exact I I mat mat (Test.regular_iff_exact.1 reg))
  have cl : ClassSpace.map P.right (W.clMod V) = W.clMod (V.scaled P F) := (map_sum ..).trans <| Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul, ClassSpace.map_twist, ClassSpace.map_cl _ ((W.isKernel i).isSheaf reg), ((W.kernel i).like_map (V' := V.scaled P F) ind hom).cl]
  let α : P.Tensor F V →ₗ[N] Fin m → P.Tensor U V := .pi fun i => P.tensorMap₂ (.proj i ∘ₗ E.toLinearMap) .id
  let β : (Fin m → P.Tensor U V) →ₗ[N] P.Tensor F V := .lsum N _ ℕ fun i => P.tensorMap₂ (E.symm.toLinearMap ∘ₗ .single F (fun _ => U) i) .id
  have βα : β ∘ₗ α = .id := Pairing.hom_ext fun u v => .trans (by simp [α, β]) (congrArg (P.tmul · v) (E.symm_apply_eq.2 (Finset.univ_sum_single (E u))))
  have αβ : α ∘ₗ β = .id := LinearMap.pi_ext' fun i => Pairing.hom_ext fun u v => (congrArg α (LinearMap.lsum_piSingle ..)).trans <| funext fun l => by
    obtain rfl | n := eq_or_ne l i
    exacts [by simp [α], by simp [α, n]]
  have bij : Bijective α := bijective_iff_has_inverse.2 ⟨β, LinearMap.congr_fun βα, LinearMap.congr_fun αβ⟩
  have iso : (V.scaled P F).IsHom ((V.scaled P U).pow (Fin m)) α := fun b => LinearMap.congr_fun
    (show α ∘ₗ P.tensorMap₂ .id (V.act b) = (P.tensorMap₂ .id (V.act b)).compLeft (Fin m) ∘ₗ α from Pairing.hom_ext fun u v => by ext; simp [α])
  have small : W.test.Regular (V.scaled P U) := ((Test.regular_congr iso bij).1 big).retract (f := .pi fun _ => .id) (g := .proj (⟨0, pos⟩ : Fin m))
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl
  have fin : Module.Finite N (V.scaled P U) := (P.isTensor (U := U) (V := V)).finite
  have proj : Module.Projective N (V.scaled P U) := (P.isTensor (U := U) (V := V)).projective
  refine ⟨_, fin, proj, small, P.realModuleDim_tensor.trans_le (by rw [dim]; gcongr), ?_⟩
  rw [cl, clMod_congr iso bij, clMod_pi fun _ => small, Fin.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

end Reach
end Window
end GaussianCohomology
