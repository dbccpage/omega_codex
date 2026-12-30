import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Depth.AffineAcyclicity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
noncomputable section
open Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.Depth
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {J : Type} [Fintype J] {L L' : Submodule ℤ (J → ℂ)} {U U' T T' : Set (J → ℂ)} {f G G' : (J → ℂ) → ℂ} {ι : ℂ →+* ℂ_[p]}
  {y y' : AddChar L ℂ} {a b : ℂ} {c : Chart ι L}

theorem tors_eq (h : IsLat L) (h' : IsLat L') (le : L' ≤ L) : tors L' = tors L := by
  have := h.1; have := h'.1
  have : IsZLattice ℝ L := ⟨h.2⟩; have : IsZLattice ℝ L' := ⟨h'.2⟩
  have := (L'.comap L.subtype).finiteQuotientOfFreeOfRankEq
    ((Submodule.comapSubtypeEquivOfLe le).finrank_eq.trans ((ZLattice.rank ℝ L').trans (ZLattice.rank ℝ L).symm))
  refine (tors_mono le).antisymm fun x ⟨m, m0, k⟩ => ?_
  obtain ⟨n, n0, e⟩ := (isOfFinAddOrder_of_finite ((L'.comap L.subtype).mkQ ⟨_, k⟩)).exists_nsmul_eq_zero
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
  exact ⟨n * m, mul_ne_zero n0.ne' m0, by rw [mul_smul]; exact e⟩

theorem lat_of : IsReg L U G → IsLat L := fun ⟨_, h, _⟩ => h.lat

theorem descend (hU : IsAff L U) (le : L' ≤ L) (h : IsReg L' U G) (per : ∀ l ∈ L, ∀ z ∈ U, G (z + l) = G z) : IsReg L U G := by
  obtain ⟨H, pol, θ, hθ, rfl⟩ := hU
  obtain ⟨m, a, ha, e⟩ := ((pol.mono (lat_of h) le).isReg_iff (theta_anti le hθ)).1 h
  have eq : a * θ = θ ^ (m + 1) * G := by ext z; by_cases k : θ z = 0 <;> simp [k, e]; field_simp; ring
  refine (pol.isReg_iff hθ).2 ⟨m + 1, θ ^ (m + 1) * G, ⟨fun z => eq ▸ (ha.1 z).mul (hθ.1 z), fun l hl => ?_⟩, fun z k => by simp [k]⟩
  ext z
  rw [shift_apply, Pi.mul_apply, ← mul_assoc, ← shift_apply, (pow_mem_theta hθ _).2 l hl]
  by_cases k : θ z = 0
  · simp [k]
  · rw [per l hl z k]; rfl

variable (ι y a U T) in
def sec : Set ((J → ℂ) → ℂ) :=
  {G | ((∃ L' ≤ L, IsReg L' U G) ∧ ∀ l : L, ∀ z ∈ U, G (z + l) = y l * G z) ∧ ∀ x ∈ T, ‖ι (G x)‖ ≤ ‖ι a‖}

theorem sec_anti (h : U' ⊆ U) (k : T' ⊆ T) : sec U T ι y a ⊆ sec U' T' ι y a := fun _ ⟨⟨⟨_, le, r⟩, e⟩, n⟩ =>
  ⟨⟨⟨_, le, r.subset h⟩, fun l z m => e l z (h m)⟩, fun x m => n x (k m)⟩

theorem common (hl : IsLat L) : (∃ L' ≤ L, IsReg L' U G) → (∃ L' ≤ L, IsReg L' U G') → ∃ L' ≤ L, IsReg L' U G ∧ IsReg L' U G' :=
  fun ⟨_, a, h⟩ ⟨_, b, k⟩ => have l := (lat_of h).inf ((tors_eq hl (lat_of h) a).trans (tors_eq hl (lat_of k) b).symm)
    ⟨_, inf_le_left.trans a, h.mono l inf_le_left, k.mono l inf_le_right⟩

theorem sec_mul (h : G ∈ sec c.gen T ι y a) (k : G' ∈ sec c.gen T ι y' b) : G * G' ∈ sec c.gen T ι (y * y') (a * b) :=
  let ⟨_, le, r, r'⟩ := common c.pol.lat h.1.1 k.1.1
  ⟨⟨⟨_, le, r.mul r'⟩, fun l z m => by simp only [Pi.mul_apply, AddChar.mul_apply, h.1.2 l z m, k.1.2 l z m]; ring⟩,
    fun x m => by simpa using norm_mul_le_of_le (h.2 x m) (k.2 x m)⟩

theorem fn_sec (h : c.IsFn G) : G ∈ sec c.gen c.tube ι (1 : AddChar L ℂ) 1 :=
  ⟨⟨⟨L, le_rfl, h.isReg⟩, fun l z m => by simpa using h.isReg.periodic l.2 m ((c.isAff.add_mem_iff l.2).2 m)⟩,
    fun x m => by simpa using h.norm_le m⟩

variable (c) in
abbrev fns : Subring ((J → ℂ) → ℂ) := (Model.Params.fns c).toSubring

def secMod (y : AddChar L ℂ) (a : ℂ) {A} (le : A ≤ fns c) : Submodule A ((J → ℂ) → ℂ) where
  carrier := sec c.gen c.tube ι y a
  zero_mem' := ⟨⟨⟨L, le_rfl, c.isAff.isReg_const 0⟩, by simp⟩, by simp⟩
  add_mem' h k := let ⟨_, le, r, r'⟩ := common c.pol.lat h.1.1 k.1.1
    ⟨⟨⟨_, le, r.add r'⟩, fun l z m => by simp [h.1.2 l z m, k.1.2 l z m, mul_add]⟩,
      fun x m => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.2 x m) (k.2 x m))⟩
  smul_mem' g _ h := by simpa only [one_mul, sm] using sec_mul (fn_sec (le g.2)) h

variable (c) in
def toRing : fns c →+* c.ring :=
  ((RingHom.pi fun z : c.gen => Pi.evalRingHom _ z.1).comp (fns c).subtype).codRestrict _ fun G => Algebra.subset_adjoin ⟨G, G.2, rfl⟩

variable (c) in
theorem toRing_surj : Function.Surjective (toRing c) := fun g =>
  let ⟨G, h, e⟩ := Model.Params.exists_fn c g; ⟨⟨G, h⟩, Subtype.ext (funext e)⟩

theorem principal_chart (h : c.IsFn f) : ∃ c' : Chart ι L, (∀ z, z ∈ c'.gen ↔ z ∈ c.gen ∧ f z ≠ 0) ∧
    (∀ z, z ∈ c'.tube ↔ z ∈ c.tube ∧ ‖ι (f z)‖ = 1) ∧ ∀ G, c'.IsFn G → ∃ n : ℕ, c.IsFn (f ^ n * G) := by
  obtain ⟨m, a, ha, e⟩ := h
  refine ⟨⟨_, _, Model.Params.pol_add c.pol m, ha.mul c.int⟩, fun z => ?_, fun z => ⟨fun ⟨t, k⟩ => ?_, fun ⟨t, k⟩ => ⟨t.1, ?_⟩⟩,
    fun G ⟨n, b, hb, e'⟩ => ⟨n + 1, n * (m + 1) + m, b * a, by rw [form_eq]; exact hb.mul ha, fun z k => frac_eq k (e z k) (e' z)⟩⟩
  · by_cases k : c.θ z = 0
    · simp [Chart.gen, k]
    · simp [Chart.gen, k, e z k]
  · simp only [normalisedValue_mul, map_mul, norm_mul] at k
    have t : z ∈ c.tube := ⟨t, (c.int.2 z t).antisymm (k.ge.trans (mul_le_of_le_one_left (norm_nonneg _) (ha.2 z t)))⟩
    rw [t.2, mul_one] at k
    exact ⟨t, by rw [e z (c.tube_subset_gen t), Model.Params.norm_frac t, k]⟩
  · rw [e z (c.tube_subset_gen t), Model.Params.norm_frac t] at k
    simp only [normalisedValue_mul, map_mul, norm_mul, k, t.2, mul_one]

theorem isUnit_valuationRing_of_not_norm_lt_one {b : complexPadicIntegers ι} (h : ¬ ‖ι b‖ < 1) : IsUnit b :=
  .of_mul_eq_one ⟨b.1⁻¹, show ‖ι b.1⁻¹‖ ≤ 1 by simpa using inv_le_one_of_one_le₀ (not_lt.1 h)⟩
    (Subtype.ext (mul_inv_cancel₀ fun e => h (by simp [e])))

theorem isMaximal_and_natCast_mem_of_isPrime {P : Ideal (complexPadicIntegers ι)} (hP : P.IsPrime) {a : complexPadicIntegers ι} (a0 : a.1 ≠ 0) (m : a ∈ P) :
    P.IsMaximal ∧ (p : complexPadicIntegers ι) ∈ P := by
  have key (b : complexPadicIntegers ι) (h : ‖ι b‖ < 1) : b ∈ P := by
    obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ((map_ne_zero ι).2 a0)) h
    exact hP.mem_of_pow_mem n (P.mem_of_dvd ⟨⟨b ^ n / a, show ‖ι _‖ ≤ 1 by simpa using div_le_one_of_le₀ l.le (norm_nonneg _)⟩,
      Subtype.ext (mul_div_cancel₀ (b.1 ^ n) a0).symm⟩ m)
  refine ⟨Ideal.isMaximal_iff.2 ⟨P.one_notMem, fun Q b _ n k => Q.mem_of_dvd (isUnit_valuationRing_of_not_norm_lt_one (mt (key b) n)).dvd k⟩, key _ ?_⟩
  have := (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  rwa [map_natCast, ← map_natCast ι] at this

theorem fin_order (h : G ∈ sec c.gen T ι y a) {z} (m : z ∈ c.gen) (n : G z ≠ 0) : IsOfFinOrder y := by
  obtain ⟨L', le, r⟩ := h.1.1
  obtain ⟨N, N0, k⟩ := c.pol.lat.exists_nsmul (tors_eq c.pol.lat (lat_of r) le).symm
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, N0.bot_lt, DFunLike.ext _ _ fun l => ?_⟩
  rw [AddChar.pow_apply, ← y.map_nsmul_eq_pow]
  exact (mul_eq_right₀ n).1 ((h.1.2 (N • l) z m).symm.trans (r.periodic (k l l.2) m ((c.isAff.add_mem_iff (N • l).2).2 m)))

end

variable {k : Type} [Field k] [NumberField k] {X : CMTypeData k p} {n I : Type} [Fintype n] {L : Submodule ℤ (n × X.Φ → ℂ)}
  {f G : (n × X.Φ → ℂ) → ℂ} {x : n × X.Φ → ℂ} {c c' : Chart X.ι L} {y : AddChar L ℂ} {a : ℂ}

theorem fn_div (hL : tors L = X.M n) (r : IsReg L c.gen G) (h : ∀ x ∈ c.tube, ‖X.ι (G x)‖ ≤ ‖X.ι a‖) : c.IsFn (a⁻¹ • G) :=
  (X.isFn_iff hL c).2 ⟨r.smul _, fun x m => by simpa using inv_mul_le_one_of_le₀ (h x m) (norm_nonneg _)⟩

theorem sec_fn (hL : tors L = X.M n) (h : G ∈ sec c.gen c.tube X.ι y a) (e : y = 1) : c.IsFn (a⁻¹ • G) :=
  let ⟨_, le, r⟩ := h.1.1; fn_div hL (descend c.isAff le r fun l hl z m => by simpa [e] using h.1.2 ⟨l, hl⟩ z m) h.2

set_option maxHeartbeats 400000 in
theorem exists_gen (hL : tors L = X.M n) (hy : IsOfFinOrder y) (hx : x ∈ c.tube) : ∃ e ∈ sec c.gen c.tube X.ι y 1, ‖X.ι (e x)‖ = 1 := by
  classical
  obtain ⟨N, N0, hN⟩ := hy.exists_pow_eq_one
  have yN (l) : y l ^ N = 1 := by rw [← AddChar.pow_apply, hN]; rfl
  have pol := c.pol.nsmul two_ne_zero
  obtain ⟨t, ht⟩ := Th.exists_heisenbergCommutator_eq_character pol.lat pol.pos (fun l => if h : l ∈ L then y ⟨l, h⟩ else 1)
    (fun l h => by rw [dif_pos h]; exact Complex.norm_eq_one_of_pow_eq_one (yN _) N0.ne')
    fun l h m k => by simp [h, k, add_mem h k, ← y.map_add_eq_mul]
  have ht (l : L) : Th.heisenbergCommutator (2 • c.H) l t = y l := (ht l l.2).trans (dif_pos l.2)
  have tt : t ∈ tors L := by
    have := pol.lat.1; have : IsZLattice ℝ L := ⟨pol.lat.2⟩
    have d : N • t ∈ Th.dual L (2 • c.H) := Th.mem_dual.2 fun l h => by
      obtain ⟨m, e⟩ := Th.heisenbergCommutator_eq_one_iff.1 ((ht (N • ⟨l, h⟩)).trans ((y.map_nsmul_eq_pow _ _).trans (yN _)))
      exact ⟨-m, by rw [Th.im_swap pol.pos.1, herm_nsmul_right, ← herm_nsmul_left, Int.cast_neg, ← e]; rfl⟩
    exact ⟨_, mul_ne_zero (Nat.cast_ne_zero.1 ((Th.index_dual pol).trans_ne ((map_ne_zero _).2
      (mul_ne_zero pol.pos.det_pos.ne' (Complex.ofReal_ne_zero.2 (ZLattice.covolume_ne_zero L _)))))) N0.ne',
      by rw [mul_smul]; exact L.toAddSubgroup.nsmul_relIndex_mem d⟩
  obtain ⟨w, hw⟩ := hL.le (add_mem_tors hx.1 tt)
  obtain ⟨⟨_, θ, _, int⟩, rfl : _ = _, u⟩ := X.exists_unit_two hL c.pol {w}
  have u := (u w (by simp)).2
  have sh (l : L) : shift (2 • c.H) l (shift (2 • c.H) t θ) = y l • shift (2 • c.H) t θ := by
    rw [Th.shift_comm pol.pos.1, ht, int.1.2 l l.2]
  have nm {z} (m : z ∈ c.tube) := (Model.Params.norm_frac (θ := shift (2 • c.H) t θ) m 2).trans (Model.norm_map_normalisedValue_shift pol tt m.1)
  let L' := L.map (N • LinearMap.id)
  have le : L' ≤ L := Submodule.map_le_iff_le_comap.2 fun l h => nsmul_mem (S := L) h N
  have lat : IsLat L' := pol.lat.of_nsmul one_ne_zero (fun l h => nsmul_mem (le h) 1) fun l h => ⟨N, N0.ne', l, h, rfl⟩
  refine ⟨fun z => shift (2 • c.H) t θ z / c.θ z ^ 2, ⟨⟨⟨L', le, _, pol.mono lat le, _, theta_anti le (pow_mem_theta c.int.1 2),
    shift (2 • c.H) t θ, ⟨Model.analytic_shift int.1.1, ?_⟩, fun z m => ⟨pow_ne_zero 2 m, rfl⟩⟩, fun l z _ => ?_⟩,
    fun z m => (nm m).trans_le (by simpa using int.2 _ (add_mem_tors m.1 tt))⟩, (nm hx).trans (hw ▸ u)⟩
  · rintro _ ⟨l, h, rfl⟩
    have := sh (N • (⟨l, h⟩ : L))
    rw [y.map_nsmul_eq_pow, yN, one_smul, Submodule.coe_smul_of_tower] at this
    rw [LinearMap.smul_apply, LinearMap.id_apply, this]
  · have := theta_add_period (pow_mem_theta c.int.1 2) l.2 z
    simp only [Pi.pow_apply] at this ⊢
    rw [this, Th.eigen_add (sh l), mul_div_mul_left _ _ (Complex.exp_ne_zero _), mul_div_assoc]

theorem exists_sub_chart (hL : tors L = X.M n) (m : x ∈ c.tube ∩ c'.tube) :
    ∃ f, c.IsFn f ∧ ‖X.ι (f x)‖ = 1 ∧ (∀ z, f z ≠ 0 → z ∈ c'.gen) ∧ ∀ z ∈ c.tube, ‖X.ι (f z)‖ = 1 → z ∈ c'.tube := by
  obtain ⟨N, pol⟩ := Model.Params.exists_pol c.pol c'.pol
  obtain ⟨w, rfl⟩ := hL.le m.1.1
  obtain ⟨d, e, u⟩ := X.exists_unit_two hL pol {w}
  obtain ⟨d, e, u, g, t⟩ : ∃ d : Chart X.ι L, (2 * N) • c.H = d.H ∧ emb X.Φ w ∈ d.tube ∧ d.gen ⊆ c'.gen ∧ d.tube ⊆ c'.tube :=
    ⟨d.mul (c'.mul c'), by simp only [Chart.mul, e]; module, by simp [u, m.2], by simp, by simp⟩
  refine ⟨fun z => d.θ z / c.θ z ^ (2 * N), ⟨2 * N, d.θ, e ▸ d.int, fun _ _ => rfl⟩, ?_, fun z h => g (div_ne_zero_iff.1 h).1,
    fun z m h => t ⟨m.1, ?_⟩⟩
  · rw [Model.Params.norm_frac m.1, e, u.2]
  · rwa [Model.Params.norm_frac m, e] at h

theorem extend (hL : tors L = X.M n) (a0 : a ≠ 0) (hf : c.IsFn f) {U T} (hU : ∀ z ∈ c.gen, f z ≠ 0 → z ∈ (U : Set _))
    (hT : ∀ z ∈ c.tube, ‖X.ι (f z)‖ = 1 → z ∈ (T : Set _)) (h : G ∈ sec U T X.ι y a) : ∃ m : ℕ, f ^ m * G ∈ sec c.gen c.tube X.ι y a := by
  obtain ⟨L', le, r⟩ := h.1.1
  have e := tors_eq c.pol.lat (lat_of r) le
  have td := c.tube_down (lat_of r) le e
  have hf' : (c.down (lat_of r) le).IsFn f := (X.isFn_iff (e.trans hL) _).2 ⟨hf.isReg.mono (lat_of r) le, fun x m => hf.norm_le (td.le m)⟩
  obtain ⟨d, g, t, ext⟩ := principal_chart hf'
  rw [td] at t
  obtain ⟨m, F⟩ := ext _ (fn_div (e.trans hL) (r.subset fun z m => ((g z).1 m).elim (hU z)) fun z m => h.2 z (((t z).1 m).elim (hT z)))
  have F := hf'.mul F
  have eq : f ^ (m + 1) * G = a • (f * (f ^ m * (a⁻¹ • G))) := by ext; simp [a0]; ring
  refine ⟨m + 1, ⟨⟨L', le, by rw [eq]; exact F.isReg.smul a⟩, fun l z k => ?_⟩, fun z k => ?_⟩
  · by_cases n : f z = 0
    · simp [(fn_sec hf).1.2 l z k, n]
    · simp [(fn_sec hf).1.2 l z k, h.1.2 l z (hU z k n), mul_left_comm]
  · rw [eq, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_le (td.ge k))

theorem dep_chart (hL : tors L = X.M n) (hx : x ∈ c.tube) (P : Ideal c.ring) [P.IsPrime] (hP : ∀ G, toRing c G ∈ P ↔ ‖X.ι (G.1 x)‖ < 1)
    (𝔞 : Ideal (complexPadicIntegers X.ι)) : ∃ d ≥ dim k n, Dep P d (𝔞.map (algebraMap _ _)) := by
  have := X.smooth hL c
  have g := c.tube_subset_gen hx
  have su := toRing_surj c
  have cg {F G : (n × X.Φ → ℂ) → ℂ} (h : ∀ z : c.gen, F z = G z) : fderiv ℂ F x = fderiv ℂ G x :=
    EventuallyEq.fderiv_eq ((c.isAff.isOpen.eventually_mem g).mono fun z m => h ⟨z, m⟩)
  obtain ⟨ε, hε⟩ : ∃ ε : c.ring →ₐ[complexPadicIntegers X.ι] complexPadicIntegers X.ι, ∀ G, (ε (toRing c G)).1 = G.1 x :=
    ⟨⟨((Pi.evalRingHom _ ⟨x, g⟩).comp c.ring.val.toRingHom).codRestrict _ (su.forall.2 fun G => Chart.IsFn.norm_le G.2 hx),
      fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : c.ring → Module.Dual ℂ (n × X.Φ → ℂ), ∀ G v, D (toRing c G) v = fderiv ℂ G.1 x v := by
    choose s hs using su
    exact ⟨fun g => fderiv ℂ (s g).1 x, fun G v => by
      rw [← cg (F := (s (toRing c G)).1) (G := G.1) fun z => congrArg (·.1 z) (hs (toRing c G))]; rfl⟩
  have d (G : fns c) := ((Chart.IsFn.isReg G.2).analyticAt (c.isAff.isOpen.mem_nhds g)).differentiableAt
  rw [show dim k n = Module.finrank ℂ (n × X.Φ → ℂ) by simp [dim, X.card_Φ]]
  refine dep_of_smooth ε P (su.forall.2 fun G h => isUnit_valuationRing_of_not_norm_lt_one (by rwa [hε, ← hP])) (complexPadicIntegers X.ι).subtype D (su.forall₂.2 fun a b v => ?_)
    (su.forall₂.2 fun a b v => ?_) (fun a v => (hD ⟨_, c.isFn_const a.2⟩ v).trans (by simp)) (fun v h => funext fun i => ?_) 𝔞
  · rw [← RingHom.map_add, hD]; simp [hD, fderiv_add (d a) (d b)]
  · rw [← RingHom.map_mul, hD]; simp [hD, hε, fderiv_mul (d a) (d b)]
  obtain ⟨t, ht, -, dt⟩ := Variety.reg_tangent c.isAff g (.proj i)
  obtain ⟨s, s0, m⟩ := Model.Params.exists_smul_mem X hL c (c.isAff.mem_regRing.2 ⟨t, ht, rfl⟩)
  obtain ⟨G, e⟩ := su ⟨_, m⟩
  have := h (toRing c G)
  rw [hD, cg (F := G.1) (G := s.1 • t) fun z => congrArg (·.1 z) e, (dt.const_smul s.1).fderiv] at this
  simpa [s0] using this

theorem row_chart {κ : Type} [Finite κ] (hL : X.IsLevel L) (hy : IsOfFinOrder y) (a0 : a ≠ 0) (a1 : ‖X.ι a‖ ≤ 1) (f : κ → fns c)
    (s : Finset (n → k)) (hc : ∀ z, emb X.Φ z ∈ c.tube → (∀ j, ‖X.ι ((f j).1 (emb X.Φ z))‖ < 1) → ∃ x ∈ s, X.IsConn L (z - x))
    {r : ℕ} (hr : s = ∅ ∨ r < dim k n) :
    ExactAt (fun t => (loc f (secMod y 1 le_rfl) t : Set ((n × X.Φ → ℂ) → ℂ))) (fun t => loc f (secMod y a le_rfl) t) r := by
  let α : fns c := ⟨_, c.isFn_const a1⟩
  have su := toRing_surj c
  refine exactAt_loc f _ _ r su (.span {toRing c α}) (fun g h v m => ⟨((secMod y 1 le_rfl).smul_mem g m).1, fun z t => ?_⟩) fun P hP le hf => ?_
  · obtain ⟨b, e⟩ := su.exists.1 (Ideal.mem_span_singleton'.1 h)
    have e : b.1 z * a = g.1 z := congrArg (·.1 ⟨z, c.tube_subset_gen t⟩) e
    simpa [sm, ← e] using norm_mul_le_of_le (norm_mul_le_of_le (Chart.IsFn.norm_le b.2 t) (le_refl ‖X.ι a‖)) (m.2 z t)
  have := X.smooth hL.tors c
  obtain ⟨mx, pP⟩ := isMaximal_and_natCast_mem_of_isPrime (P := P.under (complexPadicIntegers X.ι)) inferInstance (a := ⟨a, a1⟩) a0 (le (Ideal.mem_span_singleton_self _))
  rw [Ideal.mem_comap, map_natCast] at pP
  have pt (Q) (hQ : Ideal.IsMaximal Q) (le : P ≤ Q) : ∃ x ∈ s, emb X.Φ x ∈ c.tube ∧ ∀ G, toRing c G ∈ Q ↔ ‖X.ι (G.1 (emb X.Φ x))‖ < 1 := by
    obtain ⟨⟨z', _⟩, t, e⟩ := X.points hL.tors c Q (le pP)
    obtain ⟨z, rfl : _ = z'⟩ := hL.tors.le t.1
    obtain ⟨x, hx, l⟩ := hc z t fun j => (e _).1 (le (hf j))
    have l' : X.IsConn L (x - z) := fun w h => (l w h).imp fun b h => ⟨h.1, by rw [← neg_sub, smul_neg, map_neg]; exact neg_mem h.2⟩
    obtain ⟨m, k⟩ := l'.congr X hL c t
    have tr {u v : ℂ} (h : ‖X.ι (u - v)‖ < 1) (k : ‖X.ι v‖ < 1) : ‖X.ι u‖ < 1 := by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
    exact ⟨x, hx, m, fun G => (e _).trans ⟨tr (k _ G.2), tr ((l.congr X hL c m).2 _ G.2)⟩⟩
  have max := isMaximal_of_finite _ P mx s (fun x => toRing c '' {G | ‖X.ι (G.1 (emb X.Φ x))‖ < 1}) fun Q a b =>
    let ⟨x, hx, _, e⟩ := pt Q a b; ⟨x, hx, by simp only [← e]; exact su.image_preimage Q⟩
  obtain ⟨x, hx, m, eP⟩ := pt P max le_rfl
  obtain ⟨d, hd, dep⟩ := dep_chart hL.tors m P eP (.span {⟨a, a1⟩})
  rw [Ideal.map_span, image_singleton] at dep
  obtain ⟨e, he, u⟩ := exists_gen hL.tors hy m
  obtain ⟨e', he', u'⟩ := exists_gen hL.tors hy.inv m
  have F {a v} (h : v ∈ sec c.gen c.tube X.ι y a) := sec_fn hL.tors (sec_mul h he') (mul_inv_cancel y)
  refine ⟨max, ⟨d, (hr.resolve_left (Finset.ne_empty_of_mem hx)).trans_le hd, dep⟩, e, he, ⟨_, F he⟩, by simp [eP, u, u'],
    fun v h => ⟨⟨_, F h⟩, by simp only [sm]; simp; ring⟩, fun g h => Ideal.mem_span_singleton.2 (map_dvd _ ⟨⟨_, F h⟩, ?_⟩)⟩
  ext z; simp [α, sm]; field_simp

theorem exactAt_chart (hL : X.IsLevel L) (c₀ : Chart X.ι L) (c : I → Chart X.ι L) (s : Finset (n → k))
    (hc : ∀ z, emb X.Φ z ∈ c₀.tube → (∃ i, emb X.Φ z ∈ (c i).tube) ∨ ∃ x ∈ s, X.IsConn L (z - x)) (y : AddChar L ℂ) (a0 : a ≠ 0)
    {r : ℕ} (hr : s = ∅ ∨ r < dim k n) :
    ExactAt (fun s => sec (c₀.gen ∩ meet (fun i => (c i).gen) s) (c₀.tube ∩ meet (fun i => (c i).tube) s) X.ι y 1)
      (fun s => {G | ∀ x ∈ c₀.tube ∩ meet (fun i => (c i).tube) s, ‖X.ι (G x)‖ ≤ ‖X.ι a‖}) r := by
  have ex (s) : ∃ C : Chart X.ι L, C.gen = c₀.gen ∩ meet (fun i => (c i).gen) s ∧ C.tube = c₀.tube ∩ meet (fun i => (c i).tube) s := by
    induction s with
    | nil => exact ⟨c₀, by simp⟩
    | cons i s ih => obtain ⟨C, a, b⟩ := ih; exact ⟨(c i).mul C, by simp [a, b, inter_left_comm]⟩
  choose C eg et using ex
  simp only [← eg, ← et]
  by_cases h : IsOfFinOrder y ∧ ‖X.ι a‖ ≤ 1
  swap
  · refine fun G m _ => ⟨fun _ => 0, fun s _ => (secMod (c := C s) y 1 le_rfl).zero_mem, fun s e x t => ?_⟩
    rw [cob_zero, sub_zero]
    exact not_lt.1 fun l => h ⟨fin_order (m s e) ((C s).tube_subset_gen t) (by simpa using (norm_nonneg _).trans_lt l),
      by simpa using l.le.trans ((m s e).2 x t)⟩
  have le (s) : fns c₀ ≤ fns (C s) := fun G (k : c₀.IsFn G) =>
    (X.isFn_iff hL.tors _).2 ⟨k.isReg.subset fun _ m => ((eg s).le m).1, fun _ m => k.norm_le ((et s).le m).1⟩
  choose f hf f1 sg st using fun j : Σ i, ↥(c₀.tube ∩ (c i).tube) => exists_sub_chart hL.tors j.2.2
  choose V _ mV _ using fun j => principal_chart (hf j)
  obtain ⟨T, hT⟩ := X.finite_subcover hL.tors V
  have mono (a) (s t : List I) (k : s ⊆ t) : secMod y a (le s) ≤ secMod y a (le t) := by
    refine sec_anti ?_ ?_ <;> simp only [eg, et] <;> exact inter_subset_inter_right _ (meet_anti k)
  have ext {a : ℂ} (a0 : a ≠ 0) (j : Σ i, ↥(c₀.tube ∩ (c i).tube)) (t G) :=
    extend (G := G) (y := y) (U := (C (j.1 :: t)).gen) (T := (C (j.1 :: t)).tube) hL.tors a0 (le t (hf j))
    (by simp only [eg, meet_cons]; exact fun z m n => ⟨m.1, sg j z n, m.2⟩)
    (by simp only [et, meet_cons]; exact fun z m n => ⟨m.1, st j z m.1 n, m.2⟩)
  refine exactAt_of_loc (A := fns c₀) (fun j : T => ⟨f j, hf j⟩) (fun s => secMod y 1 (le s)) (fun s => secMod y a (le s)) _ (mono 1) (mono a)
    (fun _ _ m => ⟨And.right, And.intro m.1⟩) (fun j => ⟨j.1.1, fun t => ⟨ext one_ne_zero j t, ext a0 j t⟩⟩) fun t k hk =>
    row_chart hL h.1 a0 h.2 (fun j : T => ⟨f j, le t (hf j)⟩) s (fun z m n => ?_) (hr.imp_right hk.trans_lt)
  have m := ((et t).le m).1
  refine (hc z m).resolve_left fun ⟨i, hi⟩ => ?_
  obtain ⟨j, hj, l⟩ := mem_iUnion₂.1 (hT.ge (mem_iUnion.2 ⟨⟨i, _, m, hi⟩, (mV _ _).2 ⟨m, f1 ⟨i, _, m, hi⟩⟩⟩))
  exact (n ⟨j, hj⟩).ne ((mV j _).1 l).2

end ArtinSoluble.Z.K.Depth
