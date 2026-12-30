import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Connection
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Depth.TorsionLineBundles
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.IntegerAction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower
noncomputable section
open NumberField Filter Topology
open scoped Matrix
open ArtinSoluble.C.Zeta.EisensteinKronecker (chr tower tower_basis)
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
open ResidueDiscFormalGroup (At)
open ArtinSoluble.C.Zeta
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {L L' : Submodule ℤ (n × X.Φ → ℂ)} {F G : (n × X.Φ → ℂ) → ℂ} {N N' : ℕ} {y y' : n → k}

variable (X) in
theorem exists_ringHom_padicEmb_idem_conn (σ : k →+* ℂ) : ∃ f : Af k →+* ℂ_[p], padicEmb X.ι σ = f ∧ (∀ a, f (algebraMap k _ a) = X.ι (σ a)) ∧
    (σ ∈ X.Φ → f (idem X.conn) = 1) := by
  obtain ⟨w, hw, -⟩ := existsUnique_induces X.ι σ
  obtain ⟨e, -, a, -, b⟩ := padicEmb_spec hw
  exact ⟨e.comp (Ad.ev w), funext b, a, fun m => by simp [Ad.ev_idem, show w ∈ X.conn from ⟨σ, m, hw⟩]⟩

variable (X) in
theorem exists_near (u : ℂ_[p]) {ε : ℝ} (h : 0 < ε) : ∃ a, ‖X.ι a - u‖ < ε := by
  obtain ⟨a, h⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt u h
  obtain ⟨a, rfl⟩ := X.j.surjective a
  exact ⟨a, by rwa [dist_eq_norm'] at h⟩

theorem at_lat (h : At X.ι L 0 G) : IsLat L := h.ex.elim fun c _ => c.pol.lat

theorem at_mono (h : At X.ι L 0 G) (l : IsLat L') (t : tors L' = X.M n) (le : L' ≤ L) : At X.ι L' 0 G :=
  have := ResidueDiscFormalGroup.gd X l t; h.pull .id le

theorem at_fn (h : At X.ι L 0 G) : WeilPairingLegendre.Fn X.ι L {0} G := h.ex.elim fun _ h => .of_isFn h.2.isFn (by simpa using h.1)

theorem at_both (t : tors L = X.M n) (t' : tors L' = X.M n) (h : At X.ι L 0 F) (h' : At X.ι L' 0 G) :
    ∃ L, tors L = X.M n ∧ At X.ι L 0 F ∧ At X.ι L 0 G :=
  have l := (at_lat h).inf (t.trans t'.symm)
  have e := CMTypeData.TowerAvatar.tors_inf' t t'
  ⟨_, e, at_mono h l e inf_le_left, at_mono h' l e inf_le_right⟩

variable (X n) in
def A : Subalgebra ℂ ((n × X.Φ → ℂ) → ℂ) where
  carrier := {G | ∃ L, tors L = X.M n ∧ ∃ s : ℂ, s ≠ 0 ∧ ‖X.ι s‖ ≤ 1 ∧ At X.ι L 0 (s • G)}
  mul_mem' := fun ⟨_, t, s, s0, s1, h⟩ ⟨_, t', s', s0', s1', h'⟩ => let ⟨L, t, h, h'⟩ := at_both t t' h h'
    ⟨L, t, s * s', mul_ne_zero s0 s0', (complexPadicIntegers X.ι).mul_mem s1 s1', (h.mul h').of_eq fun z => by simp; ring⟩
  add_mem' := fun ⟨_, t, s, s0, s1, h⟩ ⟨_, t', s', s0', s1', h'⟩ => let ⟨L, t, h, h'⟩ := at_both t t' h h'
    ⟨L, t, s * s', mul_ne_zero s0 s0', (complexPadicIntegers X.ι).mul_mem s1 s1', ((h.smul s1').add (h'.smul s1)).of_eq fun z => by simp; ring⟩
  algebraMap_mem' a := by
    obtain ⟨s, s0, s1, h⟩ : ∃ s : ℂ, s ≠ 0 ∧ ‖X.ι s‖ ≤ 1 ∧ ‖X.ι (s * a)‖ ≤ 1 := by
      obtain l | l := le_total ‖X.ι a‖ 1
      · exact ⟨1, by simpa⟩
      · have a0 : a ≠ 0 := by simpa using one_pos.trans_le l
        exact ⟨a⁻¹, by simpa [a0] using inv_le_one_of_one_le₀ l⟩
    exact ⟨_, X.isLevel_std.tors, s, s0, s1, ResidueDiscFormalGroup.at_const ResidueDiscFormalGroup.zero_tors h⟩

theorem mem_A (t : tors L = X.M n) (h : At X.ι L 0 G) : G ∈ A X n := ⟨L, t, 1, by simpa⟩

theorem exists_at : G ∈ A X n → ∃ L, tors L = X.M n ∧ ∃ (s : ℂ) (F : _), At X.ι L 0 F ∧ s • F = G :=
  fun ⟨L, t, _, s0, _, h⟩ => ⟨L, t, _, _, h, inv_smul_smul₀ s0 G⟩

theorem an (h : G ∈ A X n) : AnalyticAt ℂ G 0 := by
  obtain ⟨L, -, s, F, a, rfl⟩ := exists_at h
  exact ((at_fn a).an rfl).const_smul

theorem comp_mem (M : Matrix n n' k) : G ∈ A X n → (fun z => G (CMTypeData.TowerAvatar.mat X M *ᵥ z)) ∈ A X n' := fun ⟨_, t, s, s0, s1, h⟩ =>
  let ⟨L, l, t, le⟩ := CMTypeData.TowerAvatar.exists_into M t
  have := ResidueDiscFormalGroup.gd X l t
  ⟨L, t, s, s0, s1, h.pull (CMTypeData.TowerAvatar.mat X M).mulVecLin le⟩

variable (X) in
def Eig (N : ℕ) (y : n → k) (G : (n × X.Φ → ℂ) → ℂ) : Prop := ∀ᶠ l in tower X n N, ∀ z, G (z + emb X.Φ l) = chr y l * G z

theorem chr_add (l : n → k) : chr (y + y') l = chr y l * chr y' l := by simp [chr, mul_add, Complex.exp_add]
theorem eig_const (a : ℂ) : Eig X N (0 : n → k) fun _ => a := .of_forall (by simp [chr])
theorem Eig.smul (h : Eig X N y G) (a : ℂ) : Eig X N y (a • G) := Eventually.mono h fun l h z => by simp [h, mul_left_comm]
theorem Eig.mul (h : Eig X N y F) (h' : Eig X N y' G) : Eig X N (y + y') (F * G) :=
  (Eventually.and h h').mono fun l h z => by simp only [Pi.mul_apply, h.1, h.2, chr_add]; ring

theorem tendsto_tower {M : Matrix n n' k} (h : ∀ i j σ, ‖X.ι ((σ : k →+* ℂ) (M i j))‖ * p ^ N' ≤ p ^ N) :
    Tendsto (M *ᵥ ·) (tower X n' N') (tower X n N) :=
  tower_basis.tendsto_right_iff.2 fun a ha => eventually_all.2 fun i =>
    (EisensteinKronecker.CechFormalProperties.eventually_int (y := a⁻¹ • M i) fun b => by
      simpa [K.emb, ha _ b.2.2, mul_assoc] using inv_mul_le_one_of_le₀ (h i b.1 b.2) (by positivity)).mono fun x h => by
      rwa [smul_dotProduct, smul_eq_mul, inv_mul_eq_div] at h

variable (p) in
theorem big (C : ℝ) : ∀ᶠ N : ℕ in atTop, C ≤ (p : ℝ) ^ N :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt)).eventually_ge_atTop C

theorem Eig.anti (h : Eig X N y G) (le : N' ≤ N) : Eig X N' y G := by
  suffices t : Tendsto ((1 : Matrix n n k) *ᵥ ·) (tower X n N') (tower X n N) by simpa only [Eig, Matrix.one_mulVec] using t.eventually h
  refine tendsto_tower fun i j σ => ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp [pow_le_pow_right₀ (Nat.one_le_cast (α := ℝ).2 hp.out.one_le) le]

theorem der_eig {l} {c : ℂ} (h : ∀ z, G (z + l) = c * G z) (z v) : fderiv ℂ G (z + l) v = c * fderiv ℂ G z v := by
  rw [← fderiv_comp_add_right, show (fun z => G (z + l)) = c • G from funext h, fderiv_const_smul_field]; rfl

variable (X) in
def om (y : n → k) (b : n × X.Φ) : ℂ_[p] := X.Ω b.2 * X.ι (b.2.1 (y b.1))

variable (X n) in
theorem der_le {d : ℝ} (d0 : 0 < d) : ∀ᶠ N in atTop, ∀ b ⦃y L G⦄, tors L = X.M n → At X.ι L 0 G → Eig X N y G →
    ‖X.ι (fderiv ℂ G 0 (Pi.single b 1)) - X.ι (G 0) * om X y b‖ ≤ d := eventually_all.2 fun b => by
  obtain ⟨C, hC⟩ := EisensteinKronecker.Evaluation₆.Conn.partial_le X b
  filter_upwards [big p (C / d)] with N hN y L G t h e
  obtain ⟨a, na, ha⟩ := tower_basis.eventually_iff.1 e
  have a0 := EisensteinKronecker.CechFormalProperties.ne_of_norm na
  obtain ⟨M, M0, int⟩ := WeilPairingLegendre.exists_den X (a * y b.1)
  have lv {a : k} (h : a ≠ 0) := EisensteinKronecker.CechLocalCohomology.isLevel_lat (X := X) (n := n) h
  obtain ⟨m, m0, le⟩ := (lv (a := M * a) (by simp [M0, a0])).lat.exists_nsmul ((lv (by simp [M0, a0])).tors.trans t.symm)
  have l := lv (a := (m * M : ℕ) * a) (by simp [m0, M0, a0])
  have := hC a (m * M) y G a0 (mul_ne_zero m0 M0) (by simpa [mul_assoc] using int.nsmul m) (at_fn <| at_mono h l.lat l.tors fun z h => by
    obtain ⟨z, rfl⟩ := l.tors.le (mem_tors h)
    rw [show z = m • (m : k)⁻¹ • z by ext; simp [m0], map_nsmul]
    exact le _ (EisensteinKronecker.CechLocalCohomology.mem_lat.2 fun i => (congrArg (IsIntegral ℤ) (by simp; ring)).mp (EisensteinKronecker.CechLocalCohomology.mem_lat.1 h i))) fun x h => by simpa using ha h 0
  rw [na _ b.2.2] at this
  exact le_of_mul_le_mul_left (this.trans ((div_le_iff₀ d0).1 hN)) (pow_pos (Nat.cast_pos.2 hp.out.pos) N)

variable (X n) in
theorem der_at {d : ℝ} (d0 : 0 < d) : ∀ᶠ N in atTop, ∀ ⦃y L⦄, tors L = X.M n → ∀ G, At X.ι L 0 G ∧ Eig X N y G → ∀ b,
    ∃ w δ, ‖X.ι w - om X y b‖ ≤ d ∧ ‖X.ι δ‖ ≤ d ∧ ∃ F, (At X.ι L 0 F ∧ Eig X N y F) ∧
      (fun z => fderiv ℂ G z (Pi.basisFun ℂ _ b)) = w • G + δ • F := by
  obtain ⟨δ, δ0, le⟩ : ∃ δ : ℂ, δ ≠ 0 ∧ ‖X.ι δ‖ ≤ d :=
    let ⟨m, h⟩ := exists_pow_lt_of_lt_one d0 (ResidueDiscFormalGroup.norm_p (ι := X.ι)); ⟨p ^ m, pow_ne_zero _ ResidueDiscFormalGroup.p_ne, by simpa using h.le⟩
  have pos : 0 < ‖X.ι δ‖ := by simpa
  filter_upwards [der_le X n pos] with N H y L t G ⟨h, e⟩ b
  obtain ⟨w, hw⟩ := exists_near X (om X y b) pos
  obtain ⟨c, c0, den⟩ := h.ex
  refine ⟨w, δ, hw.le.trans le, le, _, ⟨ResidueDiscFormalGroup.at_of_fn (Depth.fn_div (a := δ) t
    ((Depth.isReg_fderiv c.isAff.isOpen den.isFn.isReg (Pi.single b 1)).add (den.isFn.isReg.smul (-w))) fun z m => ?_) c0 fun z l m => ?_,
    Eventually.mono e fun l e z => ?_⟩, by ext; simp [δ0]⟩
  · have := H b t (At.zero ⟨h.per, c, m, den⟩) (Eventually.mono e fun l e u => (congrArg G (add_right_comm ..)).trans (e _))
    rw [fderiv_comp_add_right, zero_add] at this
    exact CMTypeData.TowerAvatar.add_le this ((norm_mul_le_of_le (den.isFn.norm_le m) (CMTypeData.TowerAvatar.rev hw.le)).trans_eq (one_mul _)) _ (by simp; ring)
  · simp [h.per z l m, der_eig fun z => (h.per z l m).trans (one_mul _).symm]
  · simp [e, der_eig e]; ring

theorem exists_conn (t : tors L = X.M n) (N : ℕ) : ∃ a : k, (∀ σ ∈ X.Φ, ‖X.ι (σ a)‖ = p ^ N) ∧
    ∀ (x : n → 𝓞 k) (c : Chart X.ι L), 0 ∈ c.tube → emb X.Φ (fun i => a * x i) ∈ c.tube := by
  obtain ⟨m, m0, hm⟩ := (hasBasis_box _).eventually_iff.1 (CMTypeData.TowerAvatar.small t)
  obtain ⟨α, hα⟩ : ∃ α, α = idem X.conn * algebraMap k (Af k) (p ^ N)⁻¹ := ⟨_, rfl⟩
  choose f ef fa f1 using exists_ringHom_padicEmb_idem_conn X
  have h1 := ((by fun_prop : Continuous fun a : Af k => algebraMap k _ (m : k)⁻¹ * X.b⁻¹.val * (a - α)).tendsto' α 0 (by simp)).eventually_mem
    (Ad.isOpen_integral_finiteAdeles₂.mem_nhds (Ad.integralFiniteAdeles₈ k).zero_mem)
  have h2 : ∀ᶠ a in 𝓝 α, ∀ σ ∈ X.Φ, padicEmb X.ι σ a ∈ Metric.sphere 0 ((p : ℝ) ^ N) := X.Φ.eventually_all.2 fun σ h =>
    ((Ad.continuous_padicEmb _ _).tendsto α).eventually_mem ((IsUltrametricDist.isOpen_sphere _ (by simp [hp.out.ne_zero])).mem_nhds
      (by rw [hα, ef, map_mul, f1 σ h, fa]; simp [WeilPairingLegendre.norm_p]))
  obtain ⟨a, h1, h2⟩ := denseRange_algebraMap.mem_nhds (h1.and h2)
  refine ⟨a, by simpa [ef, fa] using h2, fun x c c0 => (CMTypeData.co_mem_tube t c _).1 ?_⟩
  have := CMTypeData.TowerAvatar.add_tube t (CMTypeData.IsTube.add_mem ⟨L, t, c, rfl⟩ ((CMTypeData.co_mem_tube t c 0).2 (by rwa [map_zero]))
    (t := fun i => X.b⁻¹.val * α * algebraMap k _ (x i)) fun i w (h : w ∉ _) =>
      show Ad.ev w (X.b⁻¹.val * α * algebraMap k _ (x i)) = 0 by simp [hα, Ad.ev_idem, h])
    (@hm (fun i => X.b⁻¹.val * (algebraMap k _ a - α) * algebraMap k _ (x i)) ((Ad.mem_box_univ (Nat.cast_ne_zero.2 m0)).2 fun i => by
      simpa only [Pi.zero_apply, sub_zero, mul_assoc] using (Ad.integralFiniteAdeles₈ k).mul_mem h1 (Ad.alg_mem (x i)))).frequently
  refine Set.mem_of_eq_of_mem (funext fun i => ?_) this
  simp [CMTypeData.co]; ring

theorem exists_chr (χ : AddChar (n → 𝓞 k) ℂ) {M : ℕ} [NeZero M] (h : ∀ x, χ x ^ M = 1) : ∃ y : n → k, ∀ x : n → 𝓞 k, chr y (fun i => (x i : k)) = χ x := by
  have ex (x) : ∃ r : ℚ, Complex.exp (2 * Real.pi * Complex.I * r) = χ x := by
    obtain ⟨i, -, e⟩ := (Complex.isPrimitiveRoot_exp M (NeZero.ne M)).eq_pow_of_pow_eq_one (h x)
    exact ⟨i / M, by rw [← e, ← Complex.exp_nat_mul]; push_cast; ring_nf⟩
  choose r hr using ex
  have ex (i) : ∃ y : k, ∀ j, Algebra.trace ℚ k (y * integralBasis k j) = r (Pi.single i (RingOfIntegers.basis k j)) := by
    obtain ⟨y, e⟩ := ((Algebra.traceForm ℚ k).toDual (traceForm_nondegenerate ℚ k)).surjective
      ((integralBasis k).constr ℚ fun j => r (Pi.single i (RingOfIntegers.basis k j)))
    exact ⟨y, fun j => (LinearMap.congr_fun e _).trans (Module.Basis.constr_basis ..)⟩
  choose y hy using ex
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar (n → 𝓞 k) ℂ, ∀ x, ψ x = chr y fun i => x i :=
    ⟨⟨fun x => chr y fun i => x i, by simp [chr], fun _ _ => by simp [chr, dotProduct, mul_add, Finset.sum_add_distrib, Complex.exp_add]⟩, fun _ => rfl⟩
  refine ⟨y, fun x => (hψ x).symm.trans ?_⟩
  induction (Pi.basis fun _ : n => RingOfIntegers.basis k).mem_span x using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b, rfl⟩ := h
    rw [Pi.basis_apply, hψ, ← hr, ← hy, chr, dotProduct, Finset.sum_eq_single b.1 (by simp +contextual) (by simp)]; simp
  | zero => simp
  | add _ _ _ _ a b => simp only [AddChar.map_add_eq_mul, a, b]
  | smul _ _ _ a => simp only [AddChar.map_zsmul_eq_zpow, a]

theorem fourier (t : tors L = X.M n) (N : ℕ) : ∃ s : ℂ, ∀ G, At X.ι L 0 G → ∃ (I : Type) (_ : Fintype I) (y : I → n → k) (g : I → _),
    (∀ i, At X.ι L 0 (g i) ∧ Eig X N (y i) (g i)) ∧ ∑ i, s • g i = G := by
  classical
  obtain ⟨a, na, ha⟩ := exists_conn t N
  obtain ⟨f, hf⟩ : ∃ f : (n → 𝓞 k) →+ n × X.Φ → ℂ, ∀ x : n → 𝓞 k, emb X.Φ (fun i => a * x i) = f x :=
    ⟨(emb X.Φ).comp (.mk' (fun x i => a * x i) fun _ _ => funext fun _ => mul_add ..), fun _ => rfl⟩
  obtain ⟨Q, _, π, su, ker⟩ : ∃ (Q : Type) (_ : AddCommGroup Q) (π : (n → 𝓞 k) →+ Q), Function.Surjective π ∧ ∀ x, π x = 0 ↔ f x ∈ L :=
    ⟨_ ⧸ L.toAddSubgroup.comap f, inferInstance, _, QuotientAddGroup.mk'_surjective _, fun _ => QuotientAddGroup.eq_zero_iff _⟩
  have : AddGroup.FG Q := Module.Finite.iff_addGroup_fg.1 (.of_surjective π.toIntLinearMap su)
  have : Finite Q := AddCommGroup.finite_of_fg_torsion Q (su.forall.2 fun x =>
    let ⟨m, m0, h⟩ := t.ge ⟨_, hf x⟩; isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m0.bot_lt, by rwa [← map_nsmul, ker, map_nsmul]⟩)
  have := Fintype.ofFinite Q
  have ord (χ : AddChar Q ℂ) (q) : χ q ^ Fintype.card Q = 1 := by simp [← χ.map_nsmul_eq_pow]
  choose y hy using fun χ : AddChar Q ℂ => exists_chr (χ.compAddMonoidHom π) fun _ => ord χ _
  refine ⟨(Fintype.card Q)⁻¹, fun G ⟨per, c, c0, den⟩ => ?_⟩
  choose r hr using su
  have eq {q x} (h : q = π x) (z) : G (z + f (r q)) = G (z + f x) := per.eq (by simpa using (ker (r q - x)).1 (by simp [hr, h]))
  have := ResidueDiscFormalGroup.gd X c.pol.lat t
  refine ⟨AddChar Q ℂ, inferInstance, fun χ => a⁻¹ • y χ, fun χ z => ∑ q, χ (-q) * G (z + f (r q)), fun χ => ⟨ResidueDiscFormalGroup.at_sum ResidueDiscFormalGroup.zero_tors fun q _ =>
    (At.zero ⟨per, c, hf _ ▸ ha _ c c0, den⟩).smul ?_, tower_basis.eventually_iff.2 ⟨a, na, fun l h z => ?_⟩⟩, ?_⟩
  · exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α := Q))).1 (by rw [← norm_pow, ← map_pow, ord]; simp)
  · obtain ⟨x, rfl⟩ : ∃ x : n → 𝓞 k, (fun i => a * x i) = l := ⟨fun i => ⟨_, h i⟩, funext fun i => mul_div_cancel₀ _ (EisensteinKronecker.CechFormalProperties.ne_of_norm na)⟩
    have e : chr (a⁻¹ • y χ) (fun i => a * x i) = χ (π x) := Eq.trans (congrArg WeilPairingLegendre.etr (Finset.sum_congr rfl fun i _ => by
      have := EisensteinKronecker.CechFormalProperties.ne_of_norm na
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp)) (hy χ x)
    rw [hf, e, Finset.mul_sum]
    refine Fintype.sum_equiv (.addLeft (π x)) _ _ fun q => ?_
    rw [eq (x := x + r q) (by simp [hr]) z, ← mul_assoc, ← χ.map_add_eq_mul]; simp [add_assoc]
  · ext z
    rw [← Finset.smul_sum, Pi.smul_apply, Finset.sum_apply, Finset.sum_comm]
    simp [← Finset.sum_mul, AddChar.sum_apply_eq_ite, eq π.map_zero.symm]

theorem exists_sum (h : G ∈ A X n) (N : ℕ) : ∃ (I : Type) (_ : Fintype I) (y : I → n → k) (g : I → _),
    (∀ i, g i ∈ A X n ∧ Eig X N (y i) (g i)) ∧ ∑ i, g i = G := by
  obtain ⟨L, t, s, F, hF, rfl⟩ := exists_at h
  obtain ⟨c, H⟩ := fourier t N
  obtain ⟨I, _, y, g, hg, rfl⟩ := H F hF
  exact ⟨I, _, y, fun i => s • c • g i, fun i => ⟨(A X n).smul_mem ((A X n).smul_mem (mem_A t (hg i).1) _) _, ((hg i).2.smul _).smul _⟩,
    Finset.smul_sum.symm⟩

@[elab_as_elim] theorem eig_ind {P : ((n × X.Φ → ℂ) → ℂ) → Prop} (N : ℕ) (h : G ∈ A X n) (eig : ∀ y, ∀ G ∈ A X n, Eig X N y G → P G)
    (add : ∀ F ∈ A X n, ∀ G ∈ A X n, P F → P G → P (F + G)) : P G := by
  obtain ⟨I, _, y, g, k, rfl⟩ := exists_sum h N
  exact (Finset.sum_induction g (fun G => G ∈ A X n ∧ P G) (fun _ _ a b => ⟨add_mem a.1 b.1, add _ a.1 _ b.1 a.2 b.2⟩)
    ⟨zero_mem _, eig 0 0 (zero_mem _) (eig_const 0)⟩ fun i _ => ⟨(k i).1, eig _ _ (k i).1 (k i).2⟩).2

end ArtinSoluble.Z.K.ResidueDiscCover.FT
