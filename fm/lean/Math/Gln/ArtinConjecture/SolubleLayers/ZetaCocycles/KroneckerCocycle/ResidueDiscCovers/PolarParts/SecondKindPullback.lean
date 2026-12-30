import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
noncomputable section
open NumberField Filter Topology Set
open scoped Matrix Real ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
open CMTypeData CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {V V' : Set (n × X.Φ → ℂ)} {U U' : Set (n → Af k)} {G G' u u' : (n × X.Φ → ℂ) → ℂ} {F F' : (n → Af k) → ℂ_[p]} {κ : ℂ_[p]}
  {V₀ : Set (n' × X.Φ → ℂ)} {U₀ : Set (n' → Af k)}

variable (X V U) in
def Ch : Prop := ∃ L, tors L = X.M n ∧ ∃ c : Chart X.ι L, V = c.gen ∧ U = X.tube c

theorem Ch.tube : Ch X V U → X.IsTube U := fun ⟨L, t, c, _, e⟩ => ⟨L, t, c, e⟩

theorem Ch.mem (h : Ch X V U) {y} (hy : X.co y ∈ U) : emb X.Φ y ∈ V := by
  obtain ⟨L, t, c, rfl, rfl⟩ := h
  exact c.tube_subset_gen ((co_mem_tube t c y).1 hy)

theorem Ch.inter : Ch X V U → Ch X V' U' → Ch X (V ∩ V') (U ∩ U') := by
  rintro ⟨L, t, c, rfl, rfl⟩ ⟨L', t', c', rfl, rfl⟩
  obtain ⟨d, a, b⟩ := exists_inter t t' c c'
  exact ⟨_, tors_inf' t t', d, b.symm, a⟩

variable (X n) in
theorem exists_isChartFibreAndTube : ∃ V U, Ch (n := n) X V U ∧ 0 ∈ U := by
  have l := X.isLevel_std (n := n)
  obtain ⟨c, -, h⟩ := X.exists_unit_two l.tors (X.exists_pol l.lat l.tors).choose_spec {0}
  exact ⟨_, _, ⟨_, l.tors, c, rfl, rfl⟩, by simpa using (co_mem_tube l.tors c 0).2 (h 0 (by simp))⟩

theorem co_mem {L} (t : tors L = X.M n) (c : Chart X.ι L) (y) : X.co y ∈ X.tube c ↔ ‖X.ι (normalisedValue c.H c.θ (emb X.Φ y))‖ = 1 :=
  (co_mem_tube t c y).trans (and_iff_right (t.ge ⟨y, rfl⟩))

theorem isChartFibreAndTube_of_iff {L} (t : tors L = X.M n) (c : Chart X.ι L) (o : IsClopen U) (hV : ∀ z, z ∈ V ↔ c.θ z ≠ 0)
    (hU : ∀ y, X.co y ∈ U ↔ ‖X.ι (normalisedValue c.H c.θ (emb X.Φ y))‖ = 1) : Ch X V U := by
  have o' := IsTube.isClopen ⟨L, t, c, rfl⟩
  refine ⟨L, t, c, ext hV, ext fun x => (dense_co (X := X)).induction_on x ?_ fun y => (hU y).trans (co_mem t c y).symm⟩
  simp only [iff_def]
  exact (isClosed_imp o.2 o'.1).inter (isClosed_imp o'.2 o.1)

theorem Ch.translate (h : Ch X V U) (w) : ∀ᶠ l in fl X w, Ch X ((emb X.Φ l + ·) ⁻¹' V) ((w + ·) ⁻¹' U) := by
  filter_upwards [(uniform h.tube w).comap X.co] with l hl
  have cl := h.tube.isClopen
  obtain ⟨L, hL, c, rfl, rfl⟩ := h
  have hs := hL.ge ⟨l, rfl⟩
  obtain ⟨L', o, t, h⟩ := exists_shift c.pol hs
  have e (x) (hx : x ∈ tors L) : ‖X.ι (normalisedValue c.H (shift c.H (emb X.Φ l) c.θ) x)‖ = ‖X.ι (normalisedValue c.H c.θ (x + emb X.Φ l))‖ := by
    simp [normalizedValue_shift c.pol.pos.1, c.pol.norm_phase hx hs]
  refine isChartFibreAndTube_of_iff (t.trans hL) ⟨_, _, o, h _ c.int.mem, fun x hx => (e x (t.le hx)).trans_le (c.int.le _ (add_mem_tors (t.le hx) hs))⟩
    (cl.preimage (by fun_prop)) (fun z => by simp [shift_apply, Chart.gen, add_comm]) fun y => ?_
  rw [mem_preimage, add_comm, ← hl, ← map_add, co_mem hL, map_add, ← e _ (hL.ge ⟨y, rfl⟩)]

theorem pol_pull {L₀ H₀ L H} (t₀ : tors L₀ = X.M n') (o₀ : IsPol L₀ H₀) (t : tors L = X.M n) (o : IsPol L H) (A : Matrix n n' k) :
    ∃ L' ≤ L₀, tors L' = X.M n' ∧ IsPol L' (H₀ + pullbackHermitianForm (mat X A) H) ∧ ∀ a ∈ L', mat X A *ᵥ a ∈ L := by
  obtain ⟨L', -, t', h⟩ := exists_into A t
  refine ⟨_, inf_le_left, tors_inf' t₀ t', ⟨o₀.lat.inf (t₀.trans t'.symm),
    o₀.pos.add_posSemidef (o.pos.posSemidef.mul_mul_conjTranspose_same _), fun a ha b hb => ?_⟩, fun a ha => h a ha.2⟩
  obtain ⟨m, e⟩ := o₀.even a ha.1 b hb.1
  obtain ⟨m', e'⟩ := o.even _ (h a ha.2) _ (h b hb.2)
  exact ⟨m + m', by simp [e, e', mul_add]⟩

theorem co_mat (A : Matrix n n' k) (y) : A.map (algebraMap k (Af k)) *ᵥ X.co y = X.co (A *ᵥ y) := by
  funext i; simp [CMTypeData.co, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem Ch.pull (h₀ : Ch X V₀ U₀) (h : Ch X V U) (A : Matrix n n' k) :
    Ch X (V₀ ∩ (mat X A *ᵥ ·) ⁻¹' V) (U₀ ∩ (A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) := by
  have cl := h₀.tube.isClopen.inter (h.tube.isClopen.preimage (f := (A.map (algebraMap k (Af k)) *ᵥ ·)) (by fun_prop))
  obtain ⟨L₀, t₀, c₀, rfl, rfl⟩ := h₀
  obtain ⟨L, t, c, rfl, rfl⟩ := h
  obtain ⟨L', le, t', o, h⟩ := pol_pull t₀ c₀.pol t c.pol A
  have i₀ : IsInt X.ι L' c₀.H c₀.θ := (c₀.down o.lat le).int
  refine isChartFibreAndTube_of_iff t' ⟨_, _, o, i₀.mul (c.int.comp _ h)⟩ cl (by simp [Chart.gen]) fun y => ?_
  simp only [mem_inter_iff, mem_preimage, co_mat, co_mem t₀, co_mem t, normalisedValue_mul, normalizedValue_comp_mulVec, mat_emb, map_mul, norm_mul]
  have a := c₀.int.le _ (t₀.ge ⟨y, rfl⟩)
  have b := c.int.le _ (t.ge ⟨A *ᵥ y, rfl⟩)
  exact ⟨by simp +contextual, fun e => ⟨a.antisymm (e.ge.trans (mul_le_of_le_one_right (norm_nonneg _) b)),
    b.antisymm (e.ge.trans (mul_le_of_le_one_left (norm_nonneg _) a))⟩⟩

variable (X V G u) in
def IsSecondKindIntegral : Prop := ∃ L H, tors L = X.M n ∧ IsPol L H ∧ ∃ θ ∈ theta L H, ∃ η : _ → ℂ, (∀ z, AnalyticAt ℂ η z) ∧
  (∀ a ∈ L, ∀ z, η (z + a) * θ z = (η z + u a * θ z) * θ (z + a)) ∧ ∀ z ∈ V, θ z ≠ 0 ∧ G z = η z / θ z

theorem isSecondKindIntegral_zero_iff_regular : IsSecondKindIntegral X V G 0 ↔ Reg X V G := by
  constructor
  · rintro ⟨L, H, t, o, θ, m, η, an, pe, e⟩
    refine ⟨L, t, _, o.add o, _, mul_mem_theta m m, η * θ, ⟨fun z => (an z).mul (m.1 z), fun a ha => ?_⟩,
      fun z hz => by simp [e z hz, mul_div_mul_right]⟩
    ext z
    rw [shift_mul, m.2 a ha, Pi.mul_apply, shift_apply, mul_assoc, pe a ha, mul_left_comm, ← shift_apply, m.2 a ha]; simp
  · rintro ⟨L, t, H, o, θ, m, η, m', e⟩
    exact ⟨L, H, t, o, θ, m, η, m'.1, fun a ha z => by rw [theta_add_period m ha, theta_add_period m' ha, Pi.zero_apply]; ring, e⟩

theorem IsSecondKindIntegral.subset (s : V' ⊆ V) : IsSecondKindIntegral X V G u → IsSecondKindIntegral X V' G u :=
  fun ⟨L, H, t, o, θ, m, η, an, pe, e⟩ => ⟨L, H, t, o, θ, m, η, an, pe, fun z h => e z (s h)⟩

theorem IsSecondKindIntegral.add (c : ℂ) : IsSecondKindIntegral X V G u → IsSecondKindIntegral X V G' u' → IsSecondKindIntegral X V (fun z => G z + c * G' z) fun z => u z + c * u' z := by
  rintro ⟨L, H, t, o, θ, m, η, an, pe, e⟩ ⟨L', H', t', o', θ', m', η', an', pe', e'⟩
  have l := o.lat.inf (t.trans t'.symm)
  refine ⟨_, _, tors_inf' t t', (o.mono l inf_le_left).add (o'.mono l inf_le_right), _,
    mul_mem_theta (theta_anti inf_le_left m) (theta_anti inf_le_right m'), fun z => η z * θ' z + θ z * (c * η' z),
    fun z => ((an z).mul (m'.1 z)).add ((m.1 z).mul (analyticAt_const.mul (an' z))), fun a ha z => ?_, fun z hz => ?_⟩
  · simp only [Pi.mul_apply]
    linear_combination θ' (z + a) * θ' z * pe a ha.1 z + c * θ (z + a) * θ z * pe' a ha.2 z
  · simp [e z hz, e' z hz, ← mul_div_assoc, div_add_div]

theorem IsSecondKindIntegral.period : IsSecondKindIntegral X V G u → ∃ L, tors L = X.M n ∧ ∀ z ∈ V, ∀ z' ∈ V, z' - z ∈ L → G z' = G z + u (z' - z) := by
  rintro ⟨L, H, t, o, θ, m, η, an, pe, e⟩
  refine ⟨L, t, fun z hz z' hz' l => ?_⟩
  rw [(e z hz).2, (e z' hz').2, div_add' _ _ _ (e z hz).1, div_eq_div_iff (e z' hz').1 (e z hz).1]
  simpa using pe _ l z

theorem IsSecondKindIntegral.translate (l : n → k) (c : ℂ) : IsSecondKindIntegral X V G u → IsSecondKindIntegral X ((emb X.Φ l + ·) ⁻¹' V) (fun z => G (emb X.Φ l + z) - c) u := by
  rintro ⟨L, H, t, o, θ, m, η, an, pe, e⟩
  obtain ⟨L', o', t', h⟩ := exists_shift o (t.ge ⟨l, rfl⟩)
  refine ⟨_, H, tors_inf' (t'.trans t) t, o'.mono (o'.lat.inf t') inf_le_left, _, theta_anti inf_le_left (h θ m),
    shift H (emb X.Φ l) fun z => η z - c * θ z, WeilPairingLegendre.analyticAt_shift₂ (fun z => (an z).sub (analyticAt_const.mul (m.1 z))) _ _, fun a ha z => ?_, fun z hz => ?_⟩
  · have := pe a ha.2 (z + emb X.Φ l)
    simp only [shift_apply, add_right_comm z a]
    generalize Complex.exp _ = r; generalize Complex.exp _ = s
    linear_combination r * s * this
  · simp [shift_apply, mul_div_mul_left, add_comm z, e (emb X.Φ l + z) hz, sub_div]

theorem IsSecondKindIntegral.pull (A : Matrix n n' k) : Ch X V₀ U₀ → IsSecondKindIntegral X V G u →
    IsSecondKindIntegral X (V₀ ∩ (mat X A *ᵥ ·) ⁻¹' V) (fun z => G (mat X A *ᵥ z)) fun z => u (mat X A *ᵥ z) := by
  rintro ⟨L₀, t₀, c, rfl, -⟩ ⟨L, H, t, o, θ, m, η, an, pe, e⟩
  obtain ⟨L', le, t', o', h⟩ := pol_pull t₀ c.pol t o A
  refine ⟨_, _, t', o', _, mul_mem_theta (theta_anti le c.int.mem) (comp_mem_theta m _ h), fun z => c.θ z * η (mat X A *ᵥ z),
    fun z => (c.int.mem.1 z).mul ((an _).comp ((mat X A).mulVecLin.toContinuousLinearMap.analyticAt z)), fun a ha z => ?_, fun z hz => ?_⟩
  · simp only [Pi.mul_apply, Matrix.mulVec_add]
    linear_combination c.θ z * c.θ (z + a) * pe _ (h a ha) (mat X A *ᵥ z)
  · simp [e (mat X A *ᵥ z) hz.2, mul_div_mul_left, show c.θ z ≠ 0 from hz.1]

theorem limit_pull (h₀ : Ch X V₀ U₀) (h : X.IsLimit U F) (A : Matrix n n' k) :
    X.IsLimit (U₀ ∩ (A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) fun x => F (A.map (algebraMap k (Af k)) *ᵥ x) := by
  refine limit_iff.2 fun ε hε => ?_
  obtain ⟨L, t, c, G, r, s, e⟩ := h ε hε
  have r : Reg X c.gen G := ⟨L, t, r⟩
  obtain ⟨L', t', d, e1, e2⟩ := h₀.pull ⟨L, t, c, rfl, rfl⟩ A
  refine ⟨fun x => TowerAvatar.ex X G (A.map (algebraMap k (Af k)) *ᵥ x), (isSecondKindIntegral_zero_iff_regular.1 (((isSecondKindIntegral_zero_iff_regular.2 r).pull A h₀).subset e1.ge)).alg t'
    (fun x hx => e2.le ⟨hx.1, s hx.2⟩) fun x hx => ?_, fun x hx => e _ hx.2⟩
  exact ((tendsto_mulVec_fl A x).eventually (r.ev t (s hx.2))).mono fun y h => by rw [mat_emb]; exact h.2

theorem limit_const (h : X.IsTube U) (c : ℂ_[p]) : X.IsLimit U fun _ => c := limit_iff.2 fun ε hε => by
  obtain ⟨a, ha⟩ := X.j.surjective.exists.1 (UniformSpace.Completion.denseRange_coe.exists_dist_lt c hε)
  exact ⟨_, Alg.const h a, fun _ _ => (dist_eq_norm _ _).ge.trans ha.le⟩

variable (X κ V U G F u) in
structure IsSecondKindAvatar : Prop where
  ch : Ch X V U
  reg : IsSecondKindIntegral X V G u
  lim : X.IsLimit U F
  eq : ∀ y, X.co y ∈ U → F (X.co y) = X.ι (G (emb X.Φ y) - u (emb X.Φ y)) + κ * X.ι (u (emb X.Φ y))

theorem Ch.on (h : Ch X V U) (r : Reg X V G) : IsSecondKindAvatar X V U G 0 (X.padicAvatar₂ G) 0 := by
  obtain ⟨L, t, c, rfl, rfl⟩ := id h
  obtain ⟨L', t', r'⟩ := id r
  exact ⟨h, isSecondKindIntegral_zero_iff_regular.2 r, isLimit_tube_avatar t c (r'.mem_natAlg t'), fun y hy => by simp [avatar_co_eq_of_isReg t c t' r' ((co_mem_tube t c y).1 hy)]⟩

theorem IsSecondKindAvatar.mono (h : IsSecondKindAvatar X V U G u F κ) (c : Ch X V' U') (s : V' ⊆ V) (t : U' ⊆ U) : IsSecondKindAvatar X V' U' G u F κ :=
  ⟨c, h.reg.subset s, limit_mono h.lim t (eqOn_refl _ _), fun y hy => h.eq y (t hy)⟩

theorem IsSecondKindAvatar.add (h : IsSecondKindAvatar X V U G u F κ) (h' : IsSecondKindAvatar X V' U' G' u' F' κ) (c : ℂ) :
    IsSecondKindAvatar X (V ∩ V') (U ∩ U') (fun z => G z + c * G' z) (fun z => u z + c * u' z) (F + (fun _ => X.ι c) * F') κ := by
  have ch := h.ch.inter h'.ch
  have a := h.mono ch inter_subset_left inter_subset_left
  have b := h'.mono ch inter_subset_right inter_subset_right
  exact ⟨ch, a.reg.add c b.reg, a.lim.add ((limit_const ch.tube _).mul b.lim), fun y hy => by simp [a.eq y hy, b.eq y hy]; ring⟩

theorem IsSecondKindAvatar.pull (h : IsSecondKindAvatar X V U G u F κ) (h₀ : Ch X V₀ U₀) (A : Matrix n n' k) :
    IsSecondKindAvatar X (V₀ ∩ (mat X A *ᵥ ·) ⁻¹' V) (U₀ ∩ (A.map (algebraMap k (Af k)) *ᵥ ·) ⁻¹' U) (fun z => G (mat X A *ᵥ z))
      (fun z => u (mat X A *ᵥ z)) (fun x => F (A.map (algebraMap k (Af k)) *ᵥ x)) κ :=
  ⟨h₀.pull h.ch A, h.reg.pull A h₀, limit_pull h₀ h.lim A, fun y hy => by
    rw [co_mat, mat_emb]; exact h.eq _ (by rw [← co_mat]; exact hy.2)⟩

theorem IsSecondKindAvatar.translate (h : IsSecondKindAvatar X V U G u F κ) (hu : ∀ a b, u (a + b) = u a + u b) {Λ : (n → Af k) → ℂ_[p]} (c : Continuous Λ)
    (hΛ : ∀ y, Λ (X.co y) = κ * X.ι (u (emb X.Φ y))) (w) : ∀ᶠ l in fl X w,
    IsSecondKindAvatar X ((emb X.Φ l + ·) ⁻¹' V) ((w + ·) ⁻¹' U) (fun z => G (emb X.Φ l + z) - u (emb X.Φ l)) u (fun x => F (w + x) - Λ w) κ := by
  obtain ⟨L, t, pe⟩ := h.reg.period
  filter_upwards [h.ch.translate w, cauchy t w] with l ch hl
  have li : X.IsLimit ((w + ·) ⁻¹' U) fun x => F (w + x) := by simpa only [add_comm] using h.lim.translate w
  refine ⟨ch, h.reg.translate l _, by simp only [sub_eq_add_neg]; exact li.add (limit_const ch.tube _), fun y hy => ?_⟩
  have T : Tendsto X.co (fl X w) (𝓝 w) := tendsto_comap
  have N : U ∈ 𝓝 (w + X.co y) := h.ch.tube.isClopen.2.mem_nhds hy
  refine tendsto_nhds_unique (((h.lim.continuousOn.continuousAt N).tendsto.comp (T.add_const _)).sub ((c.tendsto w).comp T))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hl, (T.add_const (X.co y)).eventually_mem N] with l' h1 h2
  obtain ⟨b, rfl⟩ := add_left_surjective l l'
  simp only [Function.comp_apply]
  rw [← X.co.map_add] at h2 ⊢
  rw [h.eq _ h2, hΛ, pe (emb X.Φ l + emb X.Φ y) (ch.mem hy) _ (h.ch.mem h2) (by simpa using h1)]
  simp [hu]; ring

theorem Ch.on_translate (h : Ch X V U) (r : Reg X V G) (w) : ∀ᶠ l in fl X w,
    IsSecondKindAvatar X ((emb X.Φ l + ·) ⁻¹' V) ((w + ·) ⁻¹' U) (fun z => G (emb X.Φ l + z)) 0 (fun x => X.padicAvatar₂ G (w + x)) 0 := by
  simpa using (h.on r).translate (by simp) (Λ := 0) continuous_zero (by simp) w

end ArtinSoluble.Z.K.ResidueDiscCover.PolarPartNumerator
