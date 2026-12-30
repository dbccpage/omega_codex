import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Units
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Splitting
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Operators
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) {S : Set (Pl K)} {τ : Chr q K} {ι : Type}
namespace RankOneCoordinates
open Wang

scoped instance : MulAction Kˣ (SubspaceFlagVertex K 1) := .compHom _ (GeneralLinearGroup.scalar (Fin 1))
theorem comm (a b : GA K 1) : a * b = b * a :=
  Units.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply, i.fin_one_eq_zero, j.fin_one_eq_zero, mul_comm])
scoped instance (H : Subgroup (GA K 1)) : H.Normal := ⟨fun a h b => by rwa [comm b, mul_inv_cancel_right]⟩
scoped instance : Module R (X.one S (univ R τ)).Ch := .compHom _ (algebraMap R (Cyc R q))
theorem smul_def (a : R) (x : (X.one S (univ R τ)).Ch) : a • x = algebraMap R (Cyc R q) a • x := rfl
scoped instance : IsScalarTower R (Cyc R q) (X.one S (univ R τ)).Ch := .of_algebraMap_smul fun _ _ => rfl

theorem isDifferentialGraded_one {χ : (Af K)ˣ →* Rˣ} : IsDifferentialGraded R (X.one S χ).Ch := X.valid_sys.isDifferentialGraded₂

theorem isDifferentialGraded_restrictScalars {M : Type} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc R q) M] [Module R M] [IsScalarTower R (Cyc R q) M] (h : IsDifferentialGraded (Cyc R q) M) : IsDifferentialGraded R M :=
  ⟨fun a x => by simpa only [algebraMap_smul] using h.d_smul (algebraMap _ _ a) x,
    fun a _ _ m => by simpa only [algebraMap_smul] using h.smul_mem (algebraMap _ _ a) m, h.dd, h.d_mem, h.internal, h.neg⟩

theorem exists_scalar (γ : GeneralLinearOver K 1) : ∃ u, GeneralLinearGroup.scalar (Fin 1) u = γ :=
  ⟨γ.det, by ext i j; simp [i.fin_one_eq_zero, j.fin_one_eq_zero]⟩
theorem det_scalar (u : Kˣ) : (GeneralLinearGroup.scalar (Fin 1) u).det = u := by ext; simp
theorem scalar_smul (u : Kˣ) (v : SubspaceFlagVertex K 1) : GeneralLinearGroup.scalar (Fin 1) u • v = u • v := rfl
theorem emb_mem (lev : IsLev p S) {u : Kˣ} : X.emb (GeneralLinearGroup.scalar (Fin 1) u) ∈ latOne p S ↔ u ∈ S.unit K := by
  rw [mem_latOne X lev, X.cls_emb, det_scalar, sUnit_princ]

def fr (s : List (SubspaceFlagVertex K 1)) : Kˣ := s.headI.g.det
theorem isFrame : IsFrame (fr (K := K))
  | u, v :: _, _ => (map_mul GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) u) v.g).trans (by rw [det_scalar]; rfl)

theorem exists_addHom {W : Type} [AddCommGroup W] (θ : Multiplicative (ZMod q) → R →+ W) : ∃ F : Cyc R q →+ W, ∀ g a, F (.single g a) = θ g a :=
  ⟨.mk' (fun f => Finsupp.liftAddHom θ f.coeff) fun _ _ => map_add (Finsupp.liftAddHom θ) _ _, by simp⟩

@[scoped simp] theorem aug_single (g) (a : R) : Cyc.aug R q (.single g a) = a := by simp [Cyc.aug]
theorem val_univ (x) : (univ R τ x).val = .single (τ x) 1 := rfl
theorem aug_univ (x) : (Cyc.aug R q).toRingHom (univ R τ x) = (1 : (Af K)ˣ →* Rˣ) x := aug_single _ _

theorem cyc_ind {χ : (Af K)ˣ →* (Cyc R q)ˣ} (h : Ok p S χ) {P : (X.one S χ).Ch → Prop}
    (of : ∀ g a (c : Pic X S) s, P ((.single g a : Cyc R q) • gen X S χ c.out s)) (add : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x :=
  gen_ind X h (fun f c s => by
    induction f using MonoidAlgebra.induction_linear with
    | zero => simpa using of 1 0 c s
    | add _ _ a b => rw [add_smul]; exact add _ _ a b
    | single g a => exact of g a c s) add

theorem mem_of_dual {M : Type} [AddCommGroup M] [Module (ZMod p) M] {B : AddSubgroup M} {x : M}
    (h : ∀ f : M →+ ZMod p, (∀ y ∈ B, f y = 0) → f x = 0) : x ∈ B :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (AddSubgroup.toZModSubmodule p B) x).1 fun f hf =>
    h f.toAddMonoidHom ((Submodule.mem_dualAnnihilator f).1 hf)

theorem inj_surj {M N : Type} [AddCommGroup M] [DifferentialGrading M] [AddCommGroup N] [Module (ZMod p) N] (_ : Module (ZMod p) M) {L : List ι} (nd : L.Nodup) {V : Subgroup Kˣ}
    {t : ι → Kˣ →* Multiplicative (ZMod p)} (B : IsBase (N →+ ZMod p) fr t V L) {co : List ι → M →+ N} {G : (M →+ ZMod p) →+ List (SubspaceFlagVertex K 1) → N →+ ZMod p}
    (inj : Function.Injective G) (mem : ∀ l, G l ∈ Wang.Inv V) (surj : ∀ f ∈ Wang.Inv V, ∃ l, G l = f) (Gd : ∀ l, G (l.comp d) = δ (G l))
    (Gc : ∀ η (w : N →+ ZMod p), G (w.comp (co η)) = fun s => cl fr t η s • w) :
    (∀ x, d x = 0 → (∀ η, η.Sublist L → co η x = 0) → ∃ y, d y = x) ∧ ∀ w : List ι → N, ∃ x, d x = 0 ∧ ∀ η, η.Sublist L → co η x = w η := by
  have cb (w : _ → N →+ ZMod p) : comb fr t L w = G (∑ η ∈ L.sublists'.toFinset, (w η).comp (co η)) := by
    simp only [map_sum, Gc]; exact (List.sum_toFinset _ (List.nodup_sublists'.2 nd)).symm
  refine ⟨fun x c z => ?_, fun w => ?_⟩
  · refine mem_of_dual (p := p) (B := d.range) fun l hl => ?_
    obtain ⟨w, b, mb, e⟩ := B.span _ (mem l) (by rw [← Gd, ← G.map_zero]; exact congrArg G (AddMonoidHom.ext fun y => hl _ ⟨y, rfl⟩))
    obtain ⟨l', rfl⟩ := surj b mb
    rw [← Gd, cb, ← map_sub] at e
    have := DFunLike.congr_fun (inj e).symm x
    rwa [AddMonoidHom.sub_apply, AddMonoidHom.finsetSum_apply, Finset.sum_eq_zero fun η m => by
      exact (congrArg (w η) (z η (by simpa using m))).trans (map_zero _), sub_zero, AddMonoidHom.comp_apply, c, map_zero] at this
  · obtain ⟨x, c, e⟩ : ∑ η ∈ L.sublists'.toFinset, Pi.single (M := fun _ => N) η (w η) ∈ d.ker.map
        (∑ η ∈ L.sublists'.toFinset, (AddMonoidHom.single (fun _ => N) η).comp (co η)) := by
      refine mem_of_dual (p := p) fun l hl => ?_
      obtain ⟨l', e⟩ := exists_extend d (l.comp _) fun x c => hl _ (AddSubgroup.mem_map_of_mem _ (AddMonoidHom.mem_ker.2 c))
      have := B.indep (fun η => l.comp (.single (fun _ => N) η)) _ (mem l') (by
        rw [← Gd, cb]; exact congrArg G (AddMonoidHom.ext fun x => by simp [e]))
      rw [map_sum]; exact Finset.sum_eq_zero fun η m => DFunLike.congr_fun (this η (by simpa using m)) (w η)
    exact ⟨x, c, fun η s => by simpa [s] using congrFun e η⟩

variable (R S τ) in
def red : (X.one S (univ R τ)).Ch →ₗ[R] (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch :=
  ⟨(chg X S _ (Cyc.aug R q).toRingHom 1).toAddHom, fun a x => (LinearMap.map_smulₛₗ _ (algebraMap R (Cyc R q) a) x).trans (by simp; rfl)⟩
theorem red_smul (a : Cyc R q) (x) : red R X S τ (a • x) = Cyc.aug R q a • red R X S τ x := (chg X S _ (Cyc.aug R q).toRingHom 1).map_smulₛₗ a x

theorem nonempty_algebra (ch : (p : R) = 0) : Nonempty (Algebra (ZMod p) R) := ⟨(ZMod.castHom (ringChar.dvd ch) R).toAlgebra⟩

variable [Algebra (ZMod p) R]
theorem char : (p : R) = 0 := by rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero]

variable (R S) in
def eval (f : List (SubspaceFlagVertex K 1) → ZMod p) : (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch →ₗ[R] Pic X S → R :=
  Classical.epsilon fun F => ∀ (ℓ : GA K 1) s, F (gen X S 1 ℓ s) = f s • Pi.single (ℓ : Pic X S) (1 : R)

variable (lev : IsLev p S) {f : List (SubspaceFlagVertex K 1) → ZMod p} {t : ι → Kˣ →* Multiplicative (ZMod p)}
include lev

variable (R) in
theorem admissible_trivialCharacter : Ok p S (1 : (Af K)ˣ →* Rˣ) := ⟨lev, char (p := p) (R := R) ▸ .zero, fun _ => .const 1⟩
variable (R) in
theorem ok_univ_of_isLocallyConstant (sm : IsLocallyConstant (τ ∘ part S)) : Ok p S (univ R τ) :=
  ⟨lev, char (p := p) (R := Cyc R q) ▸ .zero, fun _ => .desc _ Units.val (sm.comp (MonoidAlgebra.of R _)) Units.val_injective⟩

theorem eval_gen (m : f ∈ Wang.Inv (⊤ : Subgroup Kˣ)) (ℓ : GA K 1) (s) : eval R X S f (gen X S 1 ℓ s) = f s • Pi.single (ℓ : Pic X S) (1 : R) := by
  have ok := admissible_trivialCharacter R lev
  have i (γ : GeneralLinearOver K 1) (s : List (SubspaceFlagVertex K 1)) : f (s.map (γ • ·)) = f s := by obtain ⟨u, rfl⟩ := exists_scalar γ; exact congrFun (m.2 u trivial) s
  obtain ⟨F, hF⟩ := gen_lift X ok (fun c s => (LinearMap.toSpanSingleton R (Pic X S → R) (f s • Pi.single c 1)).toAddMonoidHom)
    (fun c => AddMonoidHom.ext (by simp [m.1])) (by simp [i])
  refine Classical.epsilon_spec (p := fun F : _ →ₗ[R] Pic X S → R => ∀ (ℓ : GA K 1) s, F (gen X S (1 : (Af K)ˣ →* Rˣ) ℓ s) = f s • Pi.single (ℓ : Pic X S) (1 : R))
    ⟨⟨F.toAddHom, fun a => gen_ind X ok (fun b c s => by simp [smul_smul, hF]) (by simp +contextual)⟩, fun ℓ s => ?_⟩ ℓ s
  obtain ⟨y, hy, _, ⟨γ, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_left.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (ℓ : Pic X S)))
  show F _ = _
  rw [← gen_move X ok (γ := γ⁻¹) (ℓ := ℓ) (ℓ' := (ℓ : Pic X S).out) (by rwa [comm _ ℓ, ← mul_assoc, ← e, map_inv, mul_inv_cancel_right]), hF]
  simp [i]

attribute [irreducible] eval
attribute [local irreducible] Side.wt

theorem eval_d (m : f ∈ Wang.Inv (⊤ : Subgroup Kˣ)) : ∀ x, eval R X S f (d x) = eval R X S (δ f) x :=
  gen_ind X (admissible_trivialCharacter R lev) (fun a c s => by
    simp only [Sys.d_smul, map_smul, d_gen X (admissible_trivialCharacter R lev), map_cob, eval_gen X lev m, eval_gen X lev (inv_δ m)]
    exact congrArg (a • ·) (congrFun (δ_tens f _) s)) (by simp +contextual)

theorem cl_gen (η) (ℓ : GA K 1) (s) : eval R X S (cl fr t η) (gen X S 1 ℓ s) = cl fr t η s • Pi.single (ℓ : Pic X S) (1 : R) :=
  eval_gen X lev (inv_cl isFrame _ η) ℓ s

theorem cl_d (η) : ∀ x, eval R X S (cl fr t η) (d x) = 0 := by
  simp only [eval_d X lev (inv_cl isFrame _ η), δ_cl]
  exact gen_ind X (admissible_trivialCharacter R lev) (by simp [eval_gen X lev (zero_mem _)]) (by simp +contextual)

theorem cl_deg (η) (i : ℤ) (x) (m : x ∈ DifferentialGrading.X i) (ne : (η.length : ℤ) ≠ i) : eval R X S (cl fr t η) x = 0 := by
  rw [← (isDifferentialGraded_one X).part_self m]; clear m; revert x
  refine gen_ind X (admissible_trivialCharacter R lev) (fun a c s => ?_) (by simp +contextual)
  rw [map_smul, (isDifferentialGraded_one X).part_apply i (i := s.length - 1) (x := gen X S 1 _ s) (Sys.of_mem (by omega))]
  split_ifs
  · rw [map_smul, cl_gen X lev, cl_len (by omega)]; simp
  · simp

theorem cl_tr (η g) (c : Pic X S) : ∀ x, eval R X S (cl fr t η) (tr X S 1 g x) c = eval R X S (cl fr t η) x (g • c) :=
  gen_ind X (admissible_trivialCharacter R lev) (fun a c' s => by
    have : c = ((g⁻¹ * c'.out : GA K 1) : Pic X S) ↔ g • c = (c'.out : Pic X S) := eq_inv_smul_iff (g := g) (b := (c'.out : Pic X S))
    simp only [map_smul, tr_gen X (admissible_trivialCharacter R lev), cl_gen X lev, Pi.smul_apply, Pi.single_apply, this]) (by simp +contextual)

theorem cl_mass (c : Pic X S) : ∀ x, eval R X S (cl fr t []) x c = massAt R X S c x :=
  gen_ind X (admissible_trivialCharacter R lev) (fun a c' s => by
    rw [map_smul, map_smul, cl_gen X lev, massAt_gen X (admissible_trivialCharacter R lev)]
    by_cases l : s.length = 1 <;> simp [cl, l, Pi.single_apply, eq_comm (a := c)]) (by simp +contextual)

omit lev in
theorem ok_of_eq_single_of_isLocallyConstant {χ : (Af K)ˣ →* R'ˣ} {χ' : (Af K)ˣ →* (Cyc R' q)ˣ} (ok : Ok p S χ) (sm : IsLocallyConstant (τ ∘ part S))
    (e : ∀ x, (χ' x).val = .single (τ x) (χ x).val) : Ok p S χ' :=
  ⟨ok.lev, by simpa only [map_natCast] using ok.nil.map (algebraMap R' (Cyc R' q)), fun _ => .desc _ Units.val
    (by simpa only [Function.comp_def, e] using sm.comp₂ (ok.smooth 0) fun g a => MonoidAlgebra.single g a.val) Units.val_injective⟩

omit lev in
theorem isHom_cap {χ : (Af K)ˣ →* R'ˣ} (ok : Ok p S χ) (cy : IsCyc R' q) (sm : IsLocallyConstant (τ ∘ part S)) {k : ℕ} {κ} :
    IsCap X S χ τ k κ → IsHom (-k) κ := fun ⟨_, e, b⟩ => (isRed X (ok_of_eq_single_of_isLocallyConstant ok sm e) (by simp [e])).isHom_of_isIteratedBockstein cy b

set_option maxHeartbeats 300000 in
theorem cl_cap {χ : (Af K)ˣ →* R'ˣ} (ok : Ok p S χ) (cy : IsCyc R' q) (π : R' →+* R) (hπ : ∀ x, π (χ x) = 1) (sm : IsLocallyConstant (τ ∘ part S))
    (ρ : ZMod q →+* ZMod p) {a : ι} (ht : ∀ u, (t a u).toAdd = ρ (τ (part S (princ u))).toAdd) {κ} (b : IsCap X S χ τ 1 κ) (η x) (c : d x = 0) :
    eval R X S (cl fr t (a :: η)) (chg X S χ π 1 x) = (-1 : ℤ) ^ η.length • eval R X S (cl fr t η) (chg X S χ π 1 (κ x)) := by
  have hκ := isHom_cap X ok cy sm b
  have h1 := isHom_chg X ok (χ' := 1) fun x => hπ (part S x)
  suffices k : ∀ x ∈ DifferentialGrading.X (η.length + 1 : ℕ), d x = 0 →
      eval R X S (cl fr t (a :: η)) (chg X S χ π 1 x) = (-1 : ℤ) ^ η.length • eval R X S (cl fr t η) (chg X S χ π 1 (κ x)) by
    let E (η) := (eval R X S (cl fr t η)).toAddMonoidHom.comp (chg X S χ π 1).toAddMonoidHom
    refine ((apply_part (isDifferentialGraded_one X) (E (a :: η)) ?_ x).symm.trans (k _ ((isDifferentialGraded_one X).part_mem _ x) (by rw [IsDifferentialGraded.d_part, c, map_zero]))).trans
      (congrArg ((-1 : ℤ) ^ η.length • ·) (apply_part (isDifferentialGraded_one X) ((E η).comp κ.toAddMonoidHom) ?_ x))
    · exact fun i x m ne => cl_deg (t := t) X lev (a :: η) _ _ (h1.deg m) (by simpa using ne)
    · exact fun i x m ne => cl_deg (t := t) X lev η _ _ (h1.deg (hκ.deg m)) (by clear * - ne; omega)
  obtain ⟨χ', e, σ, -, s0, s1, hσ⟩ := b
  have ok' := ok_of_eq_single_of_isLocallyConstant ok sm e
  have g1 := chg_gen X ok (χ' := 1) fun x => hπ (part S x)
  have g2 := chg_gen X ok' (φ := (Cyc.aug R' q).toRingHom) (χ' := χ) (by simp [e])
  replace g2 (g b ℓ s) : chg X S χ' (Cyc.aug R' q).toRingHom χ ((.single g b : Cyc R' q) • gen X S χ' ℓ s) = b • gen X S χ ℓ s :=
    (LinearMap.map_smulₛₗ _ _ _).trans (congrArg₂ (· • ·) (aug_single g b) (g2 ℓ s))
  obtain ⟨rd, hr⟩ : ∃ rd : (X.one S χ').Ch →+ (X.one S χ).Ch, ⇑(chg X S χ' (Cyc.aug R' q).toRingHom χ) = rd :=
    ⟨(chg X S χ' (Cyc.aug R' q).toRingHom χ).toAddMonoidHom, rfl⟩
  rw [hr] at s0 s1 g2
  let C (g : Multiplicative (ZMod q)) := T fr t a (cl fr t η) - ρ g.toAdd • cl fr t η
  have i := inv_cl (t := t) isFrame ⊤ η
  have hC (u : Kˣ) (g) : sh u (C (τ (part S (princ u)) * g)) = C g := by
    show sh u (T fr t a (cl fr t η)) - ρ _ • sh u (cl fr t η) = _
    simp only [sh_T isFrame _ _ i.1, i.2 u trivial, C, ht, toAdd_mul, map_add, add_smul]; abel
  choose θ hθ using fun (c : Pic X S) s => exists_addHom (R := R') (W := Pic X S → R) fun g =>
    .mk' (fun b => C g s • π b • Pi.single c (1 : R)) (by simp [add_smul])
  obtain ⟨F, hF⟩ := gen_lift X ok' θ (fun c => MonoidAlgebra.addMonoidHom_ext (by simp [hθ, C, T, i.1])) fun γ _ c s f => by
    obtain ⟨u, rfl⟩ := exists_scalar γ
    rw [det_scalar]
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | single g b => simp only [e, MonoidAlgebra.single_mul_single, hθ, AddMonoidHom.mk'_apply, map_mul, hπ, one_mul, ← hC u g]; rfl
  have ev (η g b) (c : Pic X S) (s) : eval R X S (cl fr t η) (chg X S χ π 1 (rd ((.single g b : Cyc R' q) • gen X S χ' c.out s))) =
      cl fr t η s • π b • Pi.single c (1 : R) := by simp [g1, g2, cl_gen X lev, smul_comm (π b)]
  have Fd : ∀ y, F (d y) = eval R X S (cl fr t (a :: η)) (chg X S χ π 1 (rd y)) := cyc_ind X ok' (fun g b c s => by
    simp only [ev, Sys.d_smul, d_gen X ok', ← ArtinSoluble.Z.K.cob_smul, map_cob, hF, hθ, AddMonoidHom.mk'_apply]
    exact (congrFun (δ_tens (C g) _) s).trans (by simp [C, δ_smul, cl])) (by simp +contextual)
  have Fs : ∀ y, F (per R' q 0 • y) = -eval R X S (cl fr t η) (chg X S χ π 1 (rd y)) := cyc_ind X ok' (fun g b c s => by
    rw [ev, smul_smul, hF]
    simp [per, sub_mul, hθ, C, add_mul, sub_smul, add_smul]) fun _ _ a b => by simp only [smul_add, map_add, a, b, neg_add]
  intro x m c
  have := congrArg F (hσ 0 _ x m)
  rw [c, (σ 0).map_zero, sub_zero, Fd, map_zsmul, Fs, show rd (σ 0 x) = x from congrFun s0 x, show rd (σ (0 + 1) x) = κ x from congrFun s1 x] at this
  rw [this, pow_succ, mul_smul, neg_one_smul, neg_neg]

variable (hτ : IsRetr p S τ)
include hτ

variable (R) in
theorem isRed_red : IsRed R q (red R X S τ) := isRed X (ok_univ_of_isLocallyConstant R lev hτ.smooth) fun _ => aug_univ _
theorem red_gen (ℓ s) : red R X S τ (gen X S _ ℓ s) = gen X S 1 ℓ s := chg_gen X (ok_univ_of_isLocallyConstant R lev hτ.smooth) (fun _ => aug_univ _) ℓ s
omit lev in
variable (R) in
theorem isCyc : IsCyc R q := ⟨p, Fact.out, char, hτ.pow⟩

theorem exists_cochain : ∃ G : ((X.one S (univ R τ)).Ch →+ ZMod p) →+ List (SubspaceFlagVertex K 1) → (Pic X S → R) →+ ZMod p, Function.Injective G ∧
    (∀ l, G l ∈ Wang.Inv (S.unit K ⊓ (onK S τ).ker)) ∧ (∀ f ∈ Wang.Inv (S.unit K ⊓ (onK S τ).ker), ∃ l, G l = f) ∧ (∀ l, G (l.comp d) = δ (G l)) ∧
    ∀ η (w : (Pic X S → R) →+ ZMod p), G (w.comp (eval R X S (cl fr t η) ∘ₗ red R X S τ).toAddMonoidHom) = fun s => cl fr t η s • w := by
  have := finite_pic X S
  have := Fintype.ofFinite (Pic X S)
  have ok := ok_univ_of_isLocallyConstant R lev hτ.smooth
  obtain ⟨G, hG⟩ : ∃ G : ((X.one S (univ R τ)).Ch →+ ZMod p) →+ List (SubspaceFlagVertex K 1) → (Pic X S → R) →+ ZMod p,
      ∀ l s c a, G l s (Pi.single c a) = l ((.single 1 a : Cyc R q) • gen X S _ c.out s) :=
    ⟨.mk' (fun l s => l.comp (Fintype.linearCombination R fun c : Pic X S => gen X S (univ R τ) c.out s).toAddMonoidHom) fun _ _ => rfl,
      fun l s c a => by simp; rfl⟩
  have mv (u) (hu : u ∈ S.unit K) (g a ℓ) (s : List (SubspaceFlagVertex K 1)) : (.single (g * onK S τ u) a : Cyc R q) • gen X S (univ R τ) ℓ (s.map (u • ·)) =
      (.single g a : Cyc R q) • gen X S _ ℓ s := by
    rw [← gen_move X ok (γ := GeneralLinearGroup.scalar _ u) (ℓ := ℓ) (ℓ' := ℓ) (by rwa [comm _ ℓ, inv_mul_cancel_left, emb_mem X lev]) s,
      smul_smul, det_scalar, val_univ, MonoidAlgebra.single_mul_single, mul_one]; rfl
  choose z z1 _ z2 using fun g => exists_root hτ g⁻¹
  refine ⟨G, fun l l' e => AddMonoidHom.ext (cyc_ind X ok (fun g a c s => ?_) (by simp +contextual)), fun l => ⟨?_, fun u hu => funext fun s => ?_⟩,
    fun f m => ?_, fun l => funext fun s => ?_, fun η w => funext fun s => ?_⟩
  all_goals try refine AddMonoidHom.functions_ext _ _ _ fun c a => ?_
  · rw [← mv _ (z1 g), z2, mul_inv_cancel, ← hG, ← hG, e]
  · simp [hG, gen]
  · rw [sh_apply, hG, hG, ← mv u hu.1 1 a _ s, MonoidHom.mem_ker.1 hu.2, mul_one]
  · have k (u v) (hu : u ∈ S.unit K) (hv : v ∈ S.unit K) (e : onK S τ u = onK S τ v) : sh u f = sh v f := by
      rw [← mul_div_cancel v u, ← sh_sh, m.2 (u / v) ⟨(S.unit K).div_mem hu hv, by simp [e]⟩]
    choose θ hθ using fun (c : Pic X S) s => exists_addHom fun g => (sh (z g) f s).comp (.single (fun _ => R) c)
    obtain ⟨F, hF⟩ := gen_lift X ok θ (fun c => MonoidAlgebra.addMonoidHom_ext (by simp [hθ, sh_apply, m.1])) fun γ hγ c s b => by
      obtain ⟨u, rfl⟩ := exists_scalar γ
      rw [det_scalar]
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ a b => simp only [mul_add, map_add, a, b]
      | single g b =>
        rw [val_univ, MonoidAlgebra.single_mul_single, hθ, hθ, one_mul,
          k (z g) _ (z1 g) (mul_mem ((emb_mem X lev).1 hγ) (z1 (onK S τ u * g))) (by simp [z2]), ← sh_sh]; rfl
    refine ⟨F, funext fun s => AddMonoidHom.functions_ext _ _ _ fun c a => ?_⟩
    rw [hG, hF, hθ, m.2 _ ⟨z1 1, by simp [z2]⟩]; rfl
  · refine .trans ?_ (map_cob (AddMonoidHom.eval (N := ZMod p) (Pi.single c a : Pic X S → R)) (G l) s).symm
    simp only [hG, AddMonoidHom.comp_apply, Sys.d_smul, d_gen X ok, ← ArtinSoluble.Z.K.cob_smul, map_cob, AddMonoidHom.eval_apply_apply]
  · have : a • (Pi.single c 1 : Pic X S → R) = Pi.single c a := by ext; simp [Pi.single_apply]
    simp [hG, red_smul, red_gen X lev hτ, cl_gen X lev, smul_comm a, this, ZMod.map_smul w]

variable (R) in
theorem coords {u} {t : Fin r → Kˣ →* Multiplicative (ZMod p)} (du : IsDual (S.unit K ⊓ (onK S τ).ker) u t) :
    Coords (.finRange r) fun η => eval R X S (cl fr t η) ∘ₗ red R X S τ := by
  have h := isRed_red R X lev hτ
  obtain ⟨G, inj, mem, surj, Gd, Gc⟩ := exists_cochain (R := R) (t := t) X lev hτ
  have k := inj_surj (.compHom (X.one S (univ R τ)).Ch (algebraMap (ZMod p) R)) (List.nodup_finRange r)
    (du.isBase (W := (Pic X S → R) →+ ZMod p) isFrame (List.nodup_finRange r) List.mem_finRange) inj mem surj Gd Gc
  refine ⟨isDifferentialGraded_restrictScalars h.up,
    fun η i x m ne => cl_deg (t := t) X lev η _ (red R X S τ x) (h.hom.deg m) (by omega), fun η x => by simp [← h.hom.comm, cl_d X lev], k.1, k.2, fun a b η x c => ?_⟩
  · obtain ⟨z, m, e⟩ := cl_swap (t := t) isFrame ⊤ a b η
    have : ∀ y, eval R X S (cl fr t (a :: b :: η)) y + eval R X S (cl fr t (b :: a :: η)) y = eval R X S (δ z) y :=
      gen_ind X (admissible_trivialCharacter R lev) (fun _ _ _ => by simp only [map_smul, eval_gen X lev (inv_δ m)]; simp [cl_gen X lev, e, add_smul])
        fun _ _ a b => by simp only [map_add, ← a, ← b]; abel
    exact (this (red R X S τ x)).trans (by rw [← eval_d X lev m, h.hom.comm, c, map_zero, map_zero])

end ArtinAllFields.Zeta.RankOneChains.RankOneCoordinates
