import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.SmallTranslations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.UpperBound
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SecondPointGeneric

noncomputable section
namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open GaussianFoundations (Lin World)
open Diagonal.True (IsBoundedNearIdentity)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

theorem suits (sees : 𝓖.SeesLegs) {𝔾} (lin : 𝔾 ≤ linearGL n) : Blur.True.Suits 𝓖 𝔾 :=
  ⟨sees, fun g ψ => (FormsAsCovers.Cover.Model.maps_act 𝓖 𝓖 ⟨g, lin g.2⟩).agrees (ψ := ψ) (a := (𝓖.u ψ · |>.rep)) (𝓖.isUnits.agrees_rep ψ)⟩

theorem layered (two : 2 ≤ frank n) (sees : 𝓖.SeesLegs) : Diagonal.Layers.Layered 𝓖 := by
  have : NeZero (2 * frank n - 2) := ⟨by omega⟩
  obtain ⟨G, sub, count, h⟩ := Diagonal.Layers.exists_layers L n
  have := count.to_subtype
  have : Countable (Subgroup.closure G) := by rw [FreeGroup.closure_eq_range]; exact (Set.countable_range _).to_subtype
  have le := (Subgroup.closure_le _).2 sub
  exact h _ le Subgroup.subset_closure 𝓖 (suits sees (le.trans Blur.True.special_le))

omit [HasField n] [NeZero n] in
theorem tendsto_gauge_act (ψ : Test (Fin n) ℝ) (k) : Tendsto (fun g : GL (Fin n) 𝔸 => (g • ψ - ψ).gauge k) (𝓝 1) (𝓝 0) := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (1 : GL (Fin n) 𝔸)
  obtain ⟨N, s⟩ := ψ.steady_act c
  replace s := s.comp (f := id) (tendsto_principal.2 m)
  have this (x) : Continuous fun g : GL (Fin n) 𝔸 => (g • ψ) x := ψ.continuous.comp (Units.continuous_coe_inv.matrix_mulVec (continuous_const (y := x)))
  exact squeeze_zero' (.of_forall fun _ => Test.gauge_nonneg ..) (s.level.mono fun a l => Test.gauge_le (Test.level_sub_dvd l (by simpa using s.level.self_of_nhds)) s.ne_zero le_rfl)
    (by simpa using (s.tendsto (ψ := ψ) (fun x => (this x).tendsto' 1 _ (by rw [one_smul])) k).const_mul ((N : ℝ) ^ k))

omit [HasField n] [NeZero n] in
theorem eventually_stretches_near : ∀ᶠ R in atTop, ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, Stretches R (DistribSMul.toAddMonoidHom (Exponent n) g) := by
  obtain ⟨K, c, m⟩ := exists_compact_mem_nhds (1 : GL (Fin n) 𝔸)
  obtain ⟨⟨D, -, A, -, a⟩, D', -, A', -, b⟩ := And.intro (Test.LevelSeminormBound.of_compact c) (Test.LevelSeminormBound.of_compact (c.image Grand.Mirror.continuous_dual))
  filter_upwards [eventually_ge_atTop (D * A), eventually_ge_atTop (D' * A'), eventually_gt_atTop 1] with R x y z
  filter_upwards [m, (continuous_absDet.abs.tendsto' 1 1 (by simp)).eventually_le_const z] with g k using stretches_smul (a g k) (b _ ⟨g, k, rfl⟩) x y

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

omit [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] in
theorem tendsto_label {α : Type} (i : α) : Tendsto (fun g : α → Special n => resGL n (g i).toGL) (𝓝 1) (𝓝 1) :=
  (((isClosedEmbedding_restrictScalarsGL n).continuous.comp Matrix.SpecialLinearGroup.isInducing_toGL.continuous).comp (continuous_apply i)).tendsto' _ _ (by simp)

theorem exists_label_bound {α : Type} (i : α) : ∃ C ≥ 1, ∀ᶠ g : α → Special n in 𝓝 1, ∀ p : T.P, majorant ((g i)⁻¹ • p) ≤ C * majorant p ∧ weak ((g i)⁻¹ • p) ≤ C * weak p := by
  obtain ⟨⟨K, sym⟩, R, all, one⟩ := And.intro T.places.symmetry ((eventually_stretches_near (n := n)).and (eventually_stretches (n := Graph.base n) 1)).exists
  refine ⟨R ^ K, one_le_pow₀ one.1, ((tendsto_label i).eventually all).mono fun g first p => ?_⟩
  obtain ⟨F, eq, -⟩ := @sym _ _ _ (shift (g i)⁻¹) first one (fun q m => ⟨⟨by simpa using m.1.1, Set.mem_of_eq_of_mem
    (by ext : 1; exacts [rfl, congrArg (· • q.1.det) (detGL_special _).symm]) (Infinity.Phase.mapsTo_inPhasePairs T.bases.hi T.bases.two T.bases.rot T.bases.rot' (g i)⁻¹.toGL m.1.2)⟩,
      mapsTo_move ⟨_, restrictScalarsGL_mem n (g i)⁻¹.toGL⟩ 1 ((map_one _).trans (absDet_special _).symm) m.2⟩) (by simp [Chain.smul_G]) (by simp)
  exact T.places.injective ((eq p).1.trans (T.moves.eq _ p).symm) ▸ (eq p).2

theorem glides {α : Type} (i : α) : IsBoundedNearIdentity (𝓝 (1 : α → Special n)) (fun g (p : T.P) => (g i)⁻¹ • p) weak := by
  have near := tendsto_label (n := n) i
  refine ⟨?_, fun {u ε} m z => ?_⟩
  · exact (T.exists_label_bound i).imp fun _ => .imp_right fun h => h.mono fun _ l p => (l p).2
  obtain ⟨⟨φ, rfl⟩, k, C, bound⟩ := And.intro ((T.places.mem_units u).1 m) T.places.chains.bound
  filter_upwards [(((tendsto_gauge_act φ.1.1.val k).comp near).const_mul C).eventually_le_const (u := ε) (by simpa)] with g small p
  refine le_of_eq_of_le (congrArg _ ?_) ((bound _ p).trans (mul_le_mul small (Meets.le_weak p) (majorant_pos p).le z.le))
  simp [T.moves.eq, Over.val, Pair.val, Chain.smul_G]

theorem glides_twin : IsBoundedNearIdentity (𝓝 1) (turn (T := T) ·⁻¹) Twin.weak := by
  refine ⟨?_, fun {_ ε} m z => ?_⟩
  · choose C one bound using fun i : Fin 2 => (T.glides i).bound
    obtain ⟨M, l⟩ := Finite.exists_le C
    exact ⟨M, (one 0).trans (l 0), (eventually_all.2 bound).mono fun g k x => (Finset.sum_le_sum fun i _ =>
      (k i (Twin.π i x)).trans (mul_le_mul_of_nonneg_right (l i) (weak_pos _).le)).trans (Finset.mul_sum ..).ge⟩
  obtain ⟨u, a, v, b, rfl⟩ := Twin.mem_units.1 m
  filter_upwards [(T.glides (0 : Fin 2)).unit a z, (T.glides (1 : Fin 2)).unit b z] with g a b x
  rw [Twin.weak, Fin.sum_univ_two, mul_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (a _) (b _))

theorem pulls_turn (g) : Exact.Pulls (turn (T := T) g) := fun u h => by
  obtain ⟨C, -, bound⟩ := bound_turn (T := T) g
  induction h with
  | pull i h => exact Twin.Cone.pull i (T.moves.convex (g i) h)
  | add _ _ a b => exact Divisors.add_mem a b
  | smul z _ a => exact Divisors.smul_mem z a
  | sup _ _ a b => exact Divisors.sup_mem a b
  | limit v _ near a => exact Divisors.limit_mem fun ε z => (exists_pos_mul_lt z C).elim fun δ ⟨pos, small⟩ => ⟨_, a δ pos, fun x => (near δ pos _).trans <|
      (mul_le_mul_of_nonneg_left (bound x).1 pos.le).trans (by linarith [mul_lt_mul_of_pos_right small (majorant_pos x)])⟩

variable (full : T.IsFull)

theorem exists_exp (f) : ∃ ψ, ∀ p, T.val p (full.hom.exp ψ) = (T.place p).1.det.G f :=
  let ⟨_, _, _, h⟩ := Build.exists_exponent (HasField.pos (Graph.base n)).ne' 0
  let ⟨φ, _, e⟩ := h f; ⟨T.lowExp full φ 0, fun _ => by rw [val_lowExp, map_zero, add_zero, e]⟩

def ballBase : T.counted.Base 1 := T.tameBase full

variable {T} in
open Diagonal.True in
theorem square_over_ball (k : T.HasSquare) (A₀ : (T.ballBase k.full).counted.Atlas) : ∀ᶠ B in k.counted.aligned, ∀ ⦃A⦄ (above : k.Above A B),
    ∃ f : A₀.model.Hom above.model ((T.ballBase k.full).pull · ∘ Twin.π 0), f.change.hom = k.fibres.hom.change.hom ∧
      ∀ ψ, (above.places.val · (k.fibres.hom.exp ψ)) = (T.ballBase k.full).pull ((T.ballBase k.full).counted.val · ψ) ∘ Twin.π 0 := by
  obtain ⟨_, f, -⟩ := ((T.ballBase k.full).eventually_hom A₀).exists
  have exp (ψ) : k.fibres.hom.exp ψ = Square.expo 𝓖 𝓗 S (u := 1) 0 (k.full.hom.exp ψ) :=
    (expMap_expMap (Square.kinds 𝓖 𝓗 S 1) (.at' 0) Total.Core.lower ψ).symm
  have val (ψ) : (Total.HasSquare.val T · (k.fibres.hom.exp ψ)) = (T.ballBase k.full).pull ((T.ballBase k.full).counted.val · ψ) ∘ Twin.π 0 := funext fun p =>
    (congrArg _ (exp ψ)).trans ((Total.HasSquare.val_expo_eq_val_proj ..).trans (congrFun (Counted.Base.descends_unit (B := T.ballBase k.full) ψ).pull_eq.symm _))
  filter_upwards [A₀.eventually_maps (W' := k.counted) k.fibres.hom] with B maps A above
  obtain ⟨⟨a, p, first⟩, b, q, second⟩ := And.intro f.weak (above.over.hom 0).weak
  exact ⟨⟨⟨fun _ => f.isPull.apply _, fun c => (above.over.hom 0).isPull.convex (f.isPull.convex c)⟩, k.fibres.hom.change, (maps · |>.exp), (maps · |>.chart), fun _ ψ => val ψ.1,
    a * b, mul_pos p q, fun x => (first _).trans ((mul_le_mul_of_nonneg_left (second x) p.le).trans (mul_assoc ..).ge)⟩, rfl, val⟩

end FormsAsCovers.Summit.Total
