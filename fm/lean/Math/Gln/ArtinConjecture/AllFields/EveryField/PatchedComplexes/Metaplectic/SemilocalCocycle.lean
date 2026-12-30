import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.CocycleLimit
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.MatricesNearIdentity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.SplittingTheorem
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
open Filter Topology Function Matrix
variable {ι K : Type} [Field K] {q n N : ℕ}

theorem exists_section {E : Type} [Group E] {π : E →* GL (Fin (n + 1)) K} {ℓ C 𝔪 s τ} (h : IsSplit π ℓ C 𝔪 s τ) (Γ : Subgroup (GL (Fin (n + 1)) K))
    (mem : ∀ δ ∈ Γ, ∀ i j, (δ.val - 1) i j ∈ 𝔪) (hC : ∀ x : Kˣ, x.val - 1 ∈ 𝔪 → x ∈ C) :
    ∃ r : _ → E, (∀ γ, π (r γ) = γ) ∧ (∀ t, r (dg t) = τ t) ∧ ∀ γ, ∀ δ ∈ Γ, r (γ * δ) = r γ * s δ := by
  have : FactorsThrough (fun t => τ t / s (dg t)) fun t => (dg t : _ ⧸ Γ) := fun t t' e => by
    obtain ⟨d, rfl⟩ := mul_left_surjective t t'
    have m := mem (dg d) (by simpa using QuotientGroup.eq.1 e)
    have k (i) : (d i).val - 1 ∈ 𝔪 := by simpa using m i i
    simp only [h.tor_mul t d fun _ => hC _ (k _), map_mul, h.mul _ _ m, h.tor_near d k, mul_div_mul_right_eq_div]
  refine ⟨fun γ => extend (fun t => (dg t : _ ⧸ Γ)) (fun t => τ t / s (dg t)) 1 γ * s γ, fun γ => ?_,
    fun t => mul_eq_of_eq_div (this.extend_apply 1 t), fun γ δ m => ?_⟩
  · simp only [extend_def]; split_ifs <;> simp [h.sec, h.tor_sec]
  · simp only [QuotientGroup.mk_mul_of_mem γ m, h.mul _ _ (mem δ m), mul_assoc]

variable (F : ι → Type) [∀ v, NontriviallyNormedField (F v)] [∀ v, IsUltrametricDist (F v)] [∀ v, Algebra K (F v)]

def io : GL (Fin N) K →* ∀ v, GL (Fin N) (F v) := MonoidHom.pi fun _ => GeneralLinearGroup.map (algebraMap K _)
def iu : Kˣ →* ∀ v, (F v)ˣ := MonoidHom.pi fun v => Units.map (algebraMap K (F v))
def dd : (Fin N → ∀ v, (F v)ˣ) →* ∀ v, GL (Fin N) (F v) := .mk' (fun t v => dg (t · v)) fun s t => funext fun v => dg.map_mul (s · v) (t · v)
def pw (q : ℕ) : Subgroup (∀ v, (F v)ˣ) := .pi .univ fun _ => (powMonoidHom q).range
def lv (N : ℕ) (r : ι → ℝ) (pos : ∀ v, 0 < r v) (le : ∀ v, r v ≤ 1) : Subgroup (∀ v, GL (Fin N) (F v)) :=
  .pi .univ fun v => cg (Matrix (Fin N) (Fin N) (F v)) (r v) (pos v) (le v)

theorem io_dg_eq_dd (t : Fin N → Kˣ) : io F (dg t) = dd F fun i => iu F (t i) := funext fun _ => map_diagonalGL₅ t _

variable {F} [Fintype ι] [Nonempty ι] [∀ v, CompleteSpace (F v)]

theorem isOpen_levelSubgroup₇ {r pos le} : IsOpen (lv F N r pos le : Set (∀ v, GL (Fin N) (F v))) :=
  isOpen_set_pi Set.finite_univ fun v _ => isOpen_cg (R := Matrix (Fin N) (Fin N) (F v)) (pos := pos v) (le := le v)

theorem hasBasis_levelSubgroup : (𝓝 1).HasAntitoneBasis fun m : ℕ =>
    (lv F N (fun _ => 1 / (m + 1)) (fun _ => by positivity) fun _ => div_le_one_of_le₀ (by simp) (by positivity) : Set (∀ v, GL (Fin N) (F v))) := by
  refine ⟨⟨fun W => ⟨fun h => ?_, fun ⟨m, _, s⟩ => mem_of_superset (isOpen_levelSubgroup₇.mem_nhds (Subgroup.one_mem _)) s⟩⟩,
    fun a b l x m v _ => lt_of_lt_of_le (α := ℝ) (a := ‖(x v).val - 1‖) (m v trivial) (Nat.one_div_le_one_div l)⟩
  obtain ⟨m, -, s⟩ := ((IsOpenEmbedding.piMap fun v => Units.isOpenEmbedding_val (R := Matrix (Fin N) (Fin N) (F v))).isInducing.basis_nhds
    (x := 1) Metric.nhds_basis_ball_inv_nat_succ).mem_iff.1 h
  exact ⟨m, trivial, fun x k => s ((dist_pi_lt_iff (by positivity)).2 fun v => (dist_eq_norm _ _).trans_lt (k v trivial))⟩

theorem mem_powerSubgroup_of_norm_sub_one_lt {x : ∀ v, (F v)ˣ} (h : ∀ v, ‖(x v).val - 1‖ < ‖(q : F v)‖ ^ 2) : x ∈ pw F q := fun v _ =>
  (exists_root (h v) (.one_left _)).imp fun _ => And.left

variable (pos : ∀ v, 0 < ‖(q : F v)‖ ^ 2) (d : DenseRange fun (x : K) v => algebraMap K (F v) x)

include pos in
theorem isOpen_powerSubgroup : IsOpen (pw F q : Set (∀ v, (F v)ˣ)) := Subgroup.isOpen_mono (H₁ := .pi .univ fun v => cg (F v) _ (pos v) sq_le)
  (fun _ m => mem_powerSubgroup_of_norm_sub_one_lt fun v => m v trivial) (isOpen_set_pi Set.finite_univ fun v _ => isOpen_cg (pos := pos v) (le := sq_le))

variable (K) in
def small : NonUnitalSubring K where
  carrier := {x | ∀ v, ‖algebraMap K (F v) x‖ < ‖(q : F v)‖ ^ 2}
  zero_mem' v := by simpa using pos v
  add_mem' a b v := by rw [map_add]; exact add_lt (a v) (b v)
  neg_mem' a v := by simpa using a v
  mul_mem' a b v := by rw [map_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ((b v).le.trans sq_le)).trans_lt (a v)

theorem alg_sub (δ : GL (Fin N) K) (v i j) : algebraMap K (F v) ((δ.val - 1) i j) = ((io F δ v).val - 1) i j := by
  simp [io, one_apply]

include d
theorem denseRange_unitsEmbedding : DenseRange (iu (K := K) F) := dense_units (fun v => algebraMap K (F v)) d fun _ h => by simpa using h (Classical.arbitrary ι)

theorem denseRange_glEmbedding : DenseRange (io (K := K) (N := N) F) :=
  dense_units (R := fun v => Matrix (Fin N) (Fin N) (F v)) (fun v => (algebraMap K (F v)).mapMatrix)
    (DenseRange.comp (g := fun (x : Fin N → Fin N → ∀ v, F v) v i j => x i j v) (Surjective.denseRange fun y => ⟨fun i j v => y v i j, rfl⟩)
      (.piMap fun _ => .piMap fun _ => d) (by fun_prop)) fun x h => by
    have := (isUnit_iff_isUnit_det _).1 (h (Classical.arbitrary ι))
    rw [← RingHom.map_det] at this
    simpa [isUnit_iff_isUnit_det] using this

variable [CharZero K] (odd : Odd q) {c : GL (Fin (n + 1)) K → GL (Fin (n + 1)) K → ZMod q} (h : IsCoc c)
  (last : ∀ x y, c (dg (Pi.mulSingle (.last n) x)) (dg (Pi.mulSingle (.last n) y)) = 0)
  (comm : ∀ s t, (∀ i, iu F (s i) ∈ pw F q) → c (dg s) (dg t) = c (dg t) (dg s))
include pos odd h last comm

theorem exists_cover : ∃ ℓ, IsCover q h.π ℓ ((pw F q).comap (iu F)) (small K pos) ∧ ∀ x, (ℓ x).a = 0 := by
  refine ⟨.mk' (fun x => ⟨dg (Pi.mulSingle (.last n) x), 0⟩) fun x y => IsCoc.E.ext (by simp [Pi.mulSingle_mul]) (by simp [last]),
    ⟨odd, fun g => ⟨⟨g, 0⟩, rfl⟩, fun a (e : a.g = 1) x => IsCoc.E.ext (by simp [e]) (by simp [e, h.one, h.one', add_comm]), fun a (e : a.g = 1) => ?_, fun _ => rfl,
    fun x y s t (a : x.g = _) (b : y.g = _) m => IsCoc.E.ext (by simp only [h.mul_g, a, b, ← map_mul, mul_comm s])
      (by simp only [h.mul_a, a, b, comm s t m, add_comm x.a]), fun x m => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · have (k : ℕ) : a ^ k = ⟨1, k * a.a⟩ := by
      induction k with
      | zero => exact IsCoc.E.ext (by simp) (by simp)
      | succ k ih => rw [pow_succ, ih]; exact IsCoc.E.ext (by simp [e]) (by simp [h.one', add_mul])
    rw [this, ZMod.natCast_self, zero_mul]; rfl
  · have ne : 1 + x ≠ 0 := fun e => by simpa [eq_neg_of_add_eq_zero_right e] using (m (Classical.arbitrary ι)).trans_le sq_le
    have k (v) : ‖(iu F (.mk0 _ ne) v).val - 1‖ < ‖(q : F v)‖ ^ 2 := by simpa [iu] using m v
    exact ⟨.mk0 _ ne, mem_powerSubgroup_of_norm_sub_one_lt k, rfl, fun v => by rw [map_sub, map_one]; exact (cg (F v) _ (pos v) sq_le).inv_mem (k v)⟩
  · have o (v) : IsOpen {y : F v | ‖y‖ < ‖(q : F v)‖ ^ 2 ∧ ‖y * algebraMap K _ x‖ < ‖(q : F v)‖ ^ 2} :=
      .and (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨y, m⟩ := d.exists_mem_open (isOpen_set_pi Set.finite_univ fun v _ => (o v).inter (isOpen_compl_singleton (x := 0)))
      (Set.univ_pi_nonempty_iff.2 fun v => (dense_compl_singleton 0).inter_open_nonempty _ (o v) ⟨0, by simpa using pos v⟩)
    exact ⟨y, fun v => (m v trivial).1.1, by simpa using (m (Classical.arbitrary ι) trivial).2, fun v => by rw [map_mul]; exact (m v trivial).1.2⟩

theorem exists_cont : ∃ (C : _) (b : _ → ZMod q), IsCont (lv F (n + 1) _ pos fun _ => sq_le) C ∧ (∀ x y, C (io F x) (io F y) = b x + b y + c x y - b (x * y)) ∧
    (∀ x, b (dg (Pi.mulSingle (.last n) x)) = 0) ∧ ∀ s t, (∀ i : Fin n, t i.castSucc ∈ pw F q) → C (dd F s) (dd F t) = 0 := by
  obtain ⟨ℓ, cov, l0⟩ := exists_cover pos d odd h last comm
  obtain ⟨s, τ, sp⟩ := cov.exists_split
  set U := lv F (n + 1) _ pos fun _ => sq_le
  have o : IsOpen (U : Set (∀ v, GL (Fin (n + 1)) (F v))) := isOpen_levelSubgroup₇
  obtain ⟨r, sec, tor, mul⟩ := exists_section sp (U.comap (io F)) (fun δ m i j v => by rw [alg_sub]; exact (mat_lt (pos v)).1 (m v trivial) i j)
    fun x m => mem_powerSubgroup_of_norm_sub_one_lt fun v => by simpa [iu] using m v
  have r1 : r 1 = 1 := by rw [← dg.map_one, tor]; simpa using sp.tor_mul 1 1 fun _ => one_mem _
  have rs (δ) (m : io F δ ∈ U) : r δ = s δ := by simpa [r1] using mul 1 δ m
  let c' (x y) := (r x).a + (r y).a + c x y - (r (x * y)).a
  have z {x y} (e : r (x * y) = r x * r y) : c' x y = 0 := by simp only [c', e, h.mul_a, show ∀ x, (r x).g = x from sec, sub_self]
  have h' : IsCoc c' := ⟨fun x y w => by simp only [c', mul_assoc]; linear_combination h.assoc x y w, fun x => z (by simp [r1])⟩
  obtain ⟨C, k, e⟩ := h'.complete (denseRange_glEmbedding d) o (fun δ m x => z (by rw [mul x δ m, rs δ m])) fun g => by
    obtain ⟨a, ha⟩ := sp.conj (r g)⁻¹
    have t : Tendsto ((io F g)⁻¹ * · * io F g) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have : ∀ᶠ x : ∀ v, GL (Fin (n + 1)) (F v) in 𝓝 1, ∀ i j v, ‖algebraMap K _ a * ((x v).val - 1) i j‖ < ‖(q : F v)‖ ^ 2 :=
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun v => Tendsto.eventually_lt_const (pos v)
        ((continuous_const.mul (((Units.continuous_val.comp (_root_.continuous_apply v)).sub continuous_const).matrix_elem i j)).norm.tendsto' _ _ (by simp))
    filter_upwards [this, o.mem_nhds U.one_mem, t (o.mem_nhds U.one_mem)]
    rintro _ lt m m' δ rfl
    have e1 := ha δ fun i j v => by rw [map_mul, alg_sub]; exact lt i j v
    have e2 := mul g (g⁻¹ * δ * g) (by simpa using m')
    rw [map_inv, sec, inv_inv, inv_inv] at e1
    rw [← e1, ← rs δ m] at e2
    exact z (by simpa only [mul_assoc, mul_inv_cancel_left] using e2)
  refine ⟨C, fun x => (r x).a, k, e, fun x => by simp only [tor, sp.tor_last, l0], fun s t m => ?_⟩
  have dt := DenseRange.piMap fun _ : Fin (n + 1) => denseRange_unitsEmbedding d
  have cd : Continuous (dd (N := n + 1) F) := continuous_pi fun v => emb_gl.continuous_iff.2
    (Continuous.matrix_diagonal (A := fun (t : Fin (n + 1) → ∀ v, (F v)ˣ) i => (t i v).val) (by fun_prop))
  refine zero_of_dense (dt.prodMap dt) (k.cont.comp (cd.prodMap cd)) (y := (s, t)) (O := ⋂ i : Fin n, (·.2 i.castSucc) ⁻¹' (pw F q : Set (∀ v, (F v)ˣ)))
    (isOpen_iInter_of_finite fun i => (isOpen_powerSubgroup pos).preimage (by fun_prop)) (fun g m => ?_) (Set.mem_iInter.2 m)
  have := (e (dg g.1) (dg g.2)).trans (z (by rw [← map_mul, tor, tor, tor, sp.tor_mul _ _ fun i => Set.mem_iInter.1 m i]))
  rwa [io_dg_eq_dd, io_dg_eq_dd] at this

theorem exists_kappa (w : ι → Fin (n + 1) → ℤ) (hw : ∀ v i, w v i = w v (.last n) → i = .last n) :
    ∃ κ : GL (Fin (n + 1)) K → (∀ v, GL (Fin (n + 1)) (F v)) → ZMod q, (∀ γ γ' a, κ (γ * γ') a = κ γ (io F γ' * a) + κ γ' a - c γ γ') ∧ (∀ γ, Continuous (κ γ)) ∧
      (∀ x, κ (dg (Pi.mulSingle (.last n) x)) 1 = 0) ∧ (∀ x γ a, κ γ (a * dd F (Pi.mulSingle (.last n) x)) = κ γ a) ∧
      ∀ y : ∀ v, GL (Fin (n + 1)) (F v), (∀ v, ∃ t, InJ q (w v) t (y v).val ∨ InJ q (w v) t (y v)⁻¹.val) → ∀ γ a, κ γ (a * y) = κ γ a := by
  obtain ⟨C, b, k, e, b0, tor⟩ := exists_cont pos d odd h last comm
  have (v : ι) : ∃ ρ : (F v)ˣ, 1 < ‖(ρ ^ q).val‖ := let ⟨x, l⟩ := NormedField.exists_one_lt_norm (F v)
    ⟨.mk0 x (norm_pos_iff.1 (one_pos.trans l)), by simpa using one_lt_pow₀ l odd.pos.ne'⟩
  choose ρ big using this
  let Z : Subgroup (Fin (n + 1) → ∀ v, (F v)ˣ) :=
    { carrier := {t | (∀ v i j, w v i = w v j → t i v = t j v) ∧ ∀ i : Fin n, t i.castSucc ∈ pw F q}
      one_mem' := ⟨fun _ _ _ _ => rfl, fun _ => one_mem _⟩
      mul_mem' := fun a b => ⟨fun v i j e => congrArg₂ (· * ·) (a.1 v i j e) (b.1 v i j e), fun i => mul_mem (a.2 i) (b.2 i)⟩
      inv_mem' := fun a => ⟨fun v i j e => congrArg (·⁻¹) (a.1 v i j e), fun i => inv_mem (a.2 i)⟩ }
  have ml (x) : dd F (Pi.mulSingle (.last n) x) ∈ Z.map (dd F) := ⟨_, ⟨fun v i j e => by
    have : i = .last n ↔ j = .last n := ⟨fun k => hw v j (k ▸ e.symm), fun k => hw v i (k ▸ e)⟩
    simp only [Pi.mulSingle_apply, this], fun i => by simp⟩, rfl⟩
  obtain ⟨ϑ, ct, onZ, inv⟩ := k.exists_theta hasBasis_levelSubgroup (z := dd F fun i v => (ρ v ^ q) ^ w v i) (Z := Z.map (dd F))
    (fun m x mx ⟨l, _, t⟩ k v _ => conj_lt (z := ((ρ v ^ q) ^ w v ·)) (tendsto_pi_nhds.1 t v) (mx v trivial) k) (ZMod.natCast_self q) (fun u m t c => by
      choose r a b using fun v => exists_root (R := Matrix _ _ (F v)) (t := t v) (m v trivial) (congrFun c.eq v)
      exact ⟨r, funext a, funext b⟩)
    ⟨_, ⟨fun v i j e => by simp only [e], fun i v _ => Subgroup.zpow_mem (powMonoidHom q).range ⟨ρ v, rfl⟩ _⟩, rfl⟩
    (by rintro _ ⟨t, -, rfl⟩; exact (Commute.all _ _).map _) (by rintro _ ⟨s, -, rfl⟩ _ ⟨t, m, rfl⟩; exact tor s t m.2)
  let κ (γ a) := C (io F γ) a + ϑ a - ϑ (io F γ * a) - b γ
  have fix {y} : (∃ j, ∀ x, ϑ (x * y) = ϑ x + j + C x y) → ∀ γ a, κ γ (a * y) = κ γ a := fun ⟨j, e⟩ γ a => by
    simp only [κ, ← mul_assoc, e]; linear_combination -k.assoc (io F γ) a y
  have key (y : ∀ v, GL (Fin (n + 1)) (F v)) (m : ∀ v, ∃ t, InJ q (w v) t (y v).val) : ∀ γ a, κ γ (a * y) = κ γ a := by
    choose t m using m
    choose u lt cm lim using fun v => (m v).tendsto (big v)
    exact fix (inv y (dd F fun i v => t v i) ⟨_, ⟨fun v => (m v).const, fun i v _ => (m v).pow i⟩, rfl⟩ u (fun v _ => lt v)
      (by rintro _ ⟨s, m, rfl⟩; exact funext fun v => cm v _ (m.1 v)) (tendsto_pi_nhds.2 lim))
  refine ⟨κ, fun γ γ' a => ?_, fun γ => ?_, fun x => ?_, fun x => fix (inv _ _ (ml x) 1 (one_mem _) (fun _ _ => .one_right _) ?_), fun y m γ a => ?_⟩
  · simp only [κ, map_mul, mul_assoc]; linear_combination k.assoc (io F γ) (io F γ') a - e γ γ'
  · have : Continuous (C (io F γ)) := k.cont.comp₂ continuous_const continuous_id
    exact ((this.add ct).sub (ct.comp (continuous_const_mul _))).sub continuous_const
  · simp only [κ, k.one, b0, mul_one, io_dg_eq_dd, Pi.apply_mulSingle (fun _ => iu (K := K) F) fun _ => map_one _]
    rw [onZ _ (ml _)]; ring
  · exact tendsto_const_nhds.congr fun k => (mul_one _).trans (((Commute.all _ _).map (dd F)).pow_left k).mul_inv_cancel.symm
  · have (v : ι) : ∃ x : GL (Fin (n + 1)) (F v), (∃ t, InJ q (w v) t x.val) ∧ ∃ t, InJ q (w v) t (y v * x).val := by
      have one : InJ (F := F v) q (w v) 1 1 := ⟨fun _ _ _ => rfl, fun _ => ⟨1, one_pow _⟩, fun i j l => one_apply_ne (ne_of_apply_ne _ l.ne'),
        fun i j _ => by simpa [one_apply] using pos v⟩
      obtain ⟨t, m | m⟩ := m v
      exacts [⟨1, ⟨1, one⟩, t, by rwa [mul_one]⟩, ⟨_, ⟨t, m⟩, 1, by rwa [mul_inv_cancel]⟩]
    choose x m1 m2 using this
    rw [← key x m1, mul_assoc, key (y * x) m2]

end ArtinAllFields.EF.Sh.Meta.MetaplecticWeights
