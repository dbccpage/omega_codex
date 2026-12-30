import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.LocalRings
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾}
namespace TowerGerms
open CMTypeData.TowerAvatar ArtinSoluble.C.Rec.Disc ArtinSoluble.C.Rec.Symb

variable (Y) in
theorem frame_functions_dense : (frame Unit Y).SimpleFractionsDense := fun α ε ε0 => by
  obtain ⟨_, ⟨Ψ, a, b, rfl⟩, l⟩ := (Y.dense (X.ord Unit)).exists_dist_lt α ε0
  refine ⟨Ψ, ⟨a, b⟩, ?_⟩
  have := (frame Unit Y).fr_eq 0 (Ψ := Ψ) ⟨a, b⟩ (one_mem _)
  simp only [Pi.zero_apply, zero_add, pow_one] at this
  rw [this, ← dist_eq_norm]
  exact l.le

theorem approx_of_T {ι G : Type} [Fintype ι] {D : Disc p ι G} (𝒰 : Subalgebra ℂ_[p] (G → ℂ_[p]))
    (h : ∀ i a, D.Approx {g | g ∈ 𝒰 ∧ g ∈ D.int} (D.T · i a)) (f) (m : f ∈ D.int) : D.Approx {g | g ∈ 𝒰 ∧ g ∈ D.int} f := fun ρ l ε ε0 => by
  let A : Subsemiring (G → ℂ_[p]) := {
    carrier := {f | f ∈ D.int ∧ ∃ g ∈ 𝒰.toSubring ⊓ D.int, ∀ x, D.rad x ≤ ρ → ‖f x - g x‖ ≤ ε}
    zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp [ε0.le]⟩
    one_mem' := ⟨one_mem _, 1, one_mem _, by simp [ε0.le]⟩
    add_mem' := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨add_mem a a', _, add_mem b b', fun x l => add_le (c x l) (c' x l) _ (by simp; ring)⟩
    mul_mem' := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨mul_mem a a', _, mul_mem b b', fun x l =>
      add_le (mul_le (le_one a' x) (c x l)) (mul_le (le_one b.2 x) (c' x l)) _ (by simp; ring)⟩ }
  obtain ⟨u, m, c⟩ := mem_holIn.1 m ρ l ε ε0
  obtain ⟨-, g, m, c'⟩ : u ∈ A := C.Rec.Ser.poly_ind (P := (· ∈ A)) (fun r m a =>
    A.mul_mem (x := fun _ => r) ⟨const_mem m, _, ⟨𝒰.algebraMap_mem r, const_mem m⟩, by simp [ε0.le]⟩
      (by rw [← prod_pows]; exact prod_mem fun i _ => ⟨T_mem _ _, h i _ ρ l ε ε0⟩)) (fun _ _ => add_mem) m
  exact ⟨g, m, fun x l => add_le (c x l) (c' x l) _⟩

variable [DecidableEq n] (h : IsUnif X Y ev)

variable (n) in
theorem exhaust : Frame.Exhaust fun N => (lv X n N).lvl h := by
  refine ⟨lvl_approx h, approx_of_T _ fun i a ρ l ε ε0 => ?_⟩
  obtain ⟨f, m, c⟩ := (frame Unit Y).onto (hom Unit h.1).range (frame_functions_dense Y) (fun j j0 => by
    obtain ⟨l, e⟩ := exists_level_eq_box X Unit j0
    refine ⟨l.lvl h, fun a => ((Set.ext_iff.1 e (j • a.1)).symm.trans ?_).trans (Set.ext_iff.1 (exists_level_eq_box X Unit (Nat.factorial_ne_zero 0)).choose_spec a.1)⟩
    have : algebraMap k (Af k) (j : k)⁻¹ * j = 1 := by rw [← map_natCast (algebraMap k (Af k)), ← map_mul]; simp [j0]
    simp [Ad.mem_box_univ, j0, ← mul_assoc, this]) (mor_at () (ix k n i).2 a) ρ l ε ε0
  obtain ⟨N, _, ⟨G, rfl⟩, c'⟩ := (lvl_approx h f m.1 m.2 ε ε0).exists
  refine ⟨fun x => LatticeWithClosure.e h.1 _ G fun _ => x (ix k n i).1, ⟨⟨⟨_, LatticeWithClosure.pull_germ _ G.2 (.of fun _ j => if j = (ix k n i).1 then 1 else 0)⟩, funext fun x => ?_⟩,
    IsMor.comp_mem (E := 𝔾.ProductDisc Unit) (φ := fun (x : n → 𝔾.G) _ => x (ix k n i).1) (fun _ => mor_at _ _) (LatticeWithClosure.e_int _ _ G)⟩, fun x b => ?_⟩
  · exact (h.comap (LatticeWithClosure.hom _ G).2 _ _).trans (congrArg (LatticeWithClosure.e h.1 _ G) (by simp))
  exact add_le (c (fun _ => x (ix k n i).1) (le_trans (ReciprocityFractions.rad_le.2 ⟨norm_nonneg _, fun _ => (ReciprocityFractions.le_rad (D := 𝔾.D) _ _).trans (rad_at x _)⟩) b))
    (c' fun _ => x (ix k n i).1) _ (sub_add_sub_cancel _ _ _).symm

theorem onto {f} (m : f ∈ (𝔾.ProductDisc n).int) : (𝔾.ProductDisc n).Approx {g | ∃ (l : LatticeWithClosure X n) (G : _), g = l.e h.1 G} f := fun ρ l ε ε0 => by
  obtain ⟨g, m, c⟩ := (exhaust n h).onto f m ρ l ε ε0
  obtain ⟨N, _, ⟨G, rfl⟩, c'⟩ := (lvl_approx h g m.1 m.2 ε ε0).exists
  exact ⟨_, ⟨_, G, rfl⟩, fun x l => add_le (c x l) (c' x) _⟩

theorem sep {x y} (e : ∀ (l : LatticeWithClosure X n) G, l.e h.1 G x = l.e h.1 G y) : x = y := by
  refine (𝔾.ProductDisc n).inj (funext fun i => AddChar.ext _ _ fun a => eq_of_forall_dist_le fun ε ε0 => ?_)
  obtain ⟨_, ⟨l, G, rfl⟩, c⟩ := onto h (T_mem i a) _ (max_lt ((𝔾.ProductDisc n).rad_lt x) ((𝔾.ProductDisc n).rad_lt y)) ε ε0
  simpa [dist_eq_norm, e] using C.Rec.Ser.sub_le' (c x (le_max_left _ _)) (c y (le_max_right _ _))

theorem sys (a : Fin (dim k n) → germs X n) (b : ∀ i, ∀ᶠ x in et X n, ‖(a i).1 x‖ ≤ 1)
    (iso : ∀ U, X.IsTube U → 0 ∉ U → ∀ᶠ x in et X n, x ∈ U → ∃ i, ‖(a i).1 x‖ = 1) : (𝔾.ProductDisc n).IsSys fun i => hom n h.1 (a i) := by
  obtain ⟨N, s⟩ := (exhaust n h).sys.exists
  generalize lv X n N = l at s
  let P (i) : (𝔾.ProductDisc n).int := ⟨hom n h.1 (a i), mem_int.2 ⟨h.mem (a i).2, hom_le h.1 _ (b i)⟩⟩
  let I := Ideal.span (insert (p : (𝔾.ProductDisc n).int) (Set.range P))
  have pI : (p : (𝔾.ProductDisc n).int) ∈ I := Ideal.subset_span (.inl rfl)
  suffices ∀ T : l.ring, T.1 0 = 0 → ⟨_, l.e_int h.1 T⟩ ∈ I.radical from
    (isSys_iff P).2 ((l.lvl h).le_rad s (Ideal.le_radical pI) fun i => this _ ((ResidueDiscFormalGroup.par X.ι l.L).zero _))
  intro T T0
  obtain ⟨N, H⟩ := (eventually_all.2 fun i => near_of_hom h (a i) (hom_le h.1 _ (b i)) (C.Rec.Ser.norm_p_pos (p := p))).exists
  choose A hA using H
  obtain ⟨c, z, d⟩ := ResidueDiscFormalGroup.At.ex T.2
  have t := l.level.tors
  obtain ⟨_, ⟨L, t', c', rfl⟩, z', H⟩ : ∀ᶠ x in et X n, ‖ex X T.1 x‖ = 1 → ∃ i, ‖ex X (A i).1 x‖ = 1 := by
    filter_upwards [show X.tube c ∈ et X n from ⟨_, ⟨_, t, c, rfl⟩, (zero_tube t).2 z, fun _ m => m.1⟩, eventually_all.2 hA,
      iso _ ⟨_, t, d.chart, rfl⟩ fun m => (d.mem_gen.1 (d.chart.tube_subset_gen ((zero_tube t).1 m))).1 T0] with x m e k u
    exact (k ((l.den_tube d m).2 u)).imp fun i u => by
      rw [← u, ← norm_neg]
      exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left (by rw [u, ← sub_eq_add_neg]; exact (e i).trans_lt ReciprocityFractions.p_lt))).symm
  obtain ⟨N', l1, l2, l3⟩ := ((eventually_level_lattice_le t).and ((eventually_level_lattice_le (lv X n N).level.tors).and (eventually_level_lattice_le t'))).exists
  generalize lv X n N' = l' at l1 l2 l3
  obtain ⟨c', -, e⟩ := exists_down t' l'.level.tors l'.level.lat l3 c'
  rw [e] at z' H
  obtain ⟨u, m, u1, i⟩ := l'.nss (fun i => ⟨(A i).1, ResidueDiscFormalGroup.At.pull (A i).2 .id l2⟩) ⟨T.1, ResidueDiscFormalGroup.At.pull T.2 .id l1⟩ c' ((zero_tube l'.level.tors).1 z') H
  let E := (l'.e h.1).codRestrict _ (l'.e_int h.1)
  have := (Ideal.span_le (I := I.comap E)).2 (Set.insert_subset (Ideal.mem_comap.2 (by rwa [map_natCast])) (Set.range_subset_iff.2 fun i =>
    (Submodule.sub_mem_iff_right I (x := P i) (Ideal.subset_span (.inr ⟨i, rfl⟩))).1 (I.mem_of_dvd (C.Rec.Ser.const_dvd (natCast_mem _ p) _
      ((Disc.norm_le_iff (mem_hol (Subtype.prop _))).1 (by exact hom_sub h.1 (a i) (LatticeWithClosure.hom _ (A i)) (hA i)))) pI))) i
  rw [Ideal.mem_comap, map_mul, map_pow] at this
  exact ⟨m, (I.unit_mul_mem_iff_mem ((isUnit_iff (E u) 0).2 (by simp [E, LatticeWithClosure.e_zero, u1]))).1 this⟩

def toTor (X : CMTypeData k p) (a : Af k) : Tor X Unit := ⟨fun _ => idem X.conn * a, fun _ w h => mul_eq_zero_of_left (if_neg h) (a w)⟩

variable (Y) in
theorem v_toTor (a) : (frame Unit Y).v (toTor X a) = fun _ => a • Y.v := funext fun _ => (mul_smul _ _ _).trans (Y.supp _)

variable (Y) in
include Y in
theorem endo (ψ : 𝔾.G →+ 𝔾.G) (m : 𝔾.D.IsMor 𝔾.D ⊤ ψ) (l : ∀ a x, ψ (algebraMap k (Af k) a • x) = algebraMap k (Af k) a • ψ x) :
    ∃ a : Af k, ∀ x, ψ x = a • x := by
  obtain ⟨a, e⟩ := (Y.zeros Unit (X.ord _)).exists_eq (x := fun _ => ψ Y.v) fun i => by
    generalize (X.ord Unit i).2 = σ
    obtain ⟨j, -, a, -, b⟩ := padicEmb_spec (existsUnique_induces X.ι σ.1).exists.choose_spec
    obtain ⟨c, e⟩ := Y.rank σ ((Y.q σ).comp ψ) (m.comp_mem (Y.q_mem σ)) fun c x => by
      rw [AddMonoidHom.comp_apply, l, Y.q_smul, b, ← a]; rfl
    simpa [Y.q_v] using e Y.v
  replace e := congrFun e ()
  generalize a.1 () = a at e
  let χ := (ψ + DistribSMul.toAddMonoidHom _ (-a)).compLeft Unit
  have m : (𝔾.ProductDisc Unit).IsMor (𝔾.ProductDisc Unit) ⊤ χ := mor_pi fun i => mor_plus (m.comp (mor_at i)) (mor_at i) (-a)
  have Z (b : Af k) : χ ((frame Unit Y).v (toTor X b)) = 0 := (𝔾.ProductDisc Unit).inj <| funext fun i => AddChar.ext _ _ fun c => by
    have C := (ReciprocityFractions.cont (frame Unit Y).zeros (m i c)).comp (show Continuous (toTor X) from .subtype_mk (by fun_prop) _)
    refine congrFun (denseRange_algebraMap.equalizer C continuous_const (funext fun b => congrArg ((𝔾.ProductDisc Unit).T · i c) ?_)) b
    rw [v_toTor]
    ext; simp only [χ, AddMonoidHom.compLeft_apply, Function.comp, AddMonoidHom.add_apply, DistribSMul.toAddMonoidHom_apply, l, ← e, Pi.zero_apply]
    module
  refine ⟨a, fun x => ?_⟩
  have : ψ x + -a • x = 0 := congrFun ((frame Unit Y).endo_zero (frame_functions_dense Y) χ m (fun b => (congrArg χ (v_toTor Y _)).symm.trans (Z (b.1 ()))) fun _ => x) ()
  rwa [neg_smul, add_neg_eq_zero] at this

variable {ev' : AuxiliaryCoverData 𝔾} (h' : IsEv X ev')

variable (n) in
theorem exists_mor : ∃ ψ, (𝔾.ProductDisc n).IsMor (𝔾.ProductDisc n) ⊤ ψ ∧ ∀ F x, hom n h' F x = hom n h.1 F (ψ x) := by
  have bd (F) (r : ℝ) (b : ∀ x, ‖hom n h.1 F x‖ ≤ r) := hom_le h' F (le_of_hom h F fun _ => b _)
  have s := (hom n h.1).rangeRestrict_surjective
  obtain ⟨θ, e⟩ : ∃ θ : _ →ₐ[ℂ_[p]] _, ∀ F, θ ((hom n h.1).rangeRestrict F) = hom n h' F :=
    ⟨_, AlgHom.liftOfSurjective_apply _ s _ fun F z => funext fun x => norm_le_zero_iff.1
      (bd F 0 (fun x => norm_le_zero_iff.2 (congrArg (·.1 x) (RingHom.mem_ker.1 z))) x)⟩
  obtain ⟨ψ, m, H⟩ := (exhaust n h).exists_mor θ (s.forall.2 fun F => by rw [e]; exact h'.mem F.2) (s.forall.2 fun F => by rw [e]; exact bd F)
    (s.forall.2 fun F => by rw [e, hom_zero]; exact (hom_zero h.1 F).symm)
  refine ⟨ψ, m, fun F x => ?_⟩
  obtain ⟨U, t, z, l⟩ := F.2
  obtain ⟨r, b⟩ := l.bounded
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℂ_[p] (max r 0)
  rw [max_lt_iff, norm_pos_iff] at hc
  have : _ = hom n h.1 (c⁻¹ • F) (ψ x) := H ((hom n h.1).rangeRestrict (c⁻¹ • F)) (mem_int.2 ⟨h.mem (c⁻¹ • F).2,
    hom_le h.1 _ ⟨U, t, z, fun x m => by simpa using inv_mul_le_one_of_le₀ ((b x m).trans hc.1.le) (norm_nonneg _)⟩⟩) x
  rw [e] at this
  simpa [hc.2] using this

include h h' in
theorem exists_scalar : ∃ a : Af k, ∀ {n : Type} [Fintype n] {F}, Germ X F → ∀ x, ev' n F x = ev n F (a • x) := by
  classical
  choose ψ m e using fun (n : Type) (_ : Fintype n) => exists_mor n h h'
  have e {n : Type} [i : Fintype n] {F} (g : Germ X F) (x) : ev' n F x = ev n F (ψ n i x) := e n i ⟨F, g⟩ x
  let χ (x) := ψ Unit inferInstance (fun _ => x) ()
  have N {n : Type} [i : Fintype n] (c : n → k) (x : n → 𝔾.G) :
      χ (∑ j, algebraMap k (Af k) (c j) • x j) = ∑ j, algebraMap k (Af k) (c j) • ψ n i x j := by
    refine congrFun (sep h (y := fun _ : Unit => _) fun l G => ?_) ()
    have g := at_germ l.level.tors G.2
    have := e (l.pull_germ G.2 (.of fun _ => c)) x
    rwa [h.comap g, h'.comap g, e g] at this
  have P {n : Type} [i : Fintype n] (x l) : ψ n i x l = χ (x l) := by simpa using (N (fun j => if j = l then 1 else 0) x).symm
  obtain ⟨a, ha⟩ := endo Y (.mk' χ fun x y => by simpa [P] using N 1 ![x, y])
    (((mor_at ()).comp (m Unit _)).comp (mor_pi (f := fun x _ => x) fun _ => isMor_id)) fun a x => by simpa [P] using N ![a] ![x]
  refine ⟨a, fun g x => (e g x).trans (congrArg _ (funext fun i => Eq.trans ?_ (ha (x i))))⟩
  exact P x i

end TowerGerms
end ArtinSoluble.Z.K.ResidueDiscCover
