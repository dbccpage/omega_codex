import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.Pairing
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.ContinuousComplement
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter Function
attribute [-simp] coe_units_inv MonoidAlgebra.of_apply
variable {p n q : ℕ} [Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}
  {θ : Chr q K} {a u g : GA K (n + 1)} {y : Mat K (n + 1) (n + 1)} (la : (Af K)ˣ → R) (b : GA K (n + 1) ⧸ lat p (n + 1) S →₀ R)

variable (n R S) in
def base : Sys R (GeneralLinearOver K (n + 1)) (SubspaceFlagVertex K (n + 1)) (GA K (n + 1) ⧸ lat p (n + 1) S →₀ R) :=
  ⟨(· • ·), fun γ => Finsupp.equivMapDomain (MulAction.toPerm (X.emb γ)), fun _ => ⊤, fun _ => ⊥⟩

theorem valid_base : (base n R X S).Valid := ⟨one_smul _, mul_smul, fun _ _ h => mul_eq_right.1 (congrArg Vx.g h),
  fun _ => ⟨fun _ _ => by ext; rfl, fun _ _ => by ext; rfl⟩, fun _ => by ext; simp [base], fun _ _ _ => by ext; simp [base, smul_smul],
  fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => trivial, by simp [base]⟩

def fn (a : GA K (n + 1)) : R := b a

theorem fn_mem : fn b ∈ coef S (cong p K (n + 1)) (⊤ : Submodule R _) := by
  induction b using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | single m r =>
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective m
    unfold fn; simp only [Finsupp.single_apply, QuotientGroup.eq]
    exact ⟨fun _ => trivial, fun u m x => by simp only [← mul_assoc, Subgroup.mul_mem_cancel_right _ (Lat.of_cong (part_mem_cong _ m))],
      (Lat.eventually (p := p) (S := S) a).mono fun x e y => by simp only [e], _,
      (isCompact_cong (p := p)).image (continuous_const_mul (part Sᶜ a)), fun x k => if_neg fun e => k ⟨_, e, by simp⟩⟩

def kk (z : space p n S θ) : R := X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (z.1.1.out, z.1.2)
def ll (j : SubspaceFlagVertex K (n + 1)) (z : space p n S θ) : Set (GA K (n + 1)) := X.zetaLattice S (cong p K (n + 1)) j (z.1.1.out, z.1.2)

theorem zlat_mul_of_mem_lat (r : Tr.Rel S y g) (m : u ∈ lat p (n + 1) S) (j) : X.zetaLattice S (cong p K (n + 1)) j (a * u, y) = X.zetaLattice S (cong p K (n + 1)) j (a, y) :=
  ((r.zetaLattice_eq_iff X r isLv_congruence_group j a _).2 ⟨by simp, by rw [inv_mul_cancel_left]; exact m⟩).symm

variable {X la} {c : Ker (n + 1) (n + 1) K R} (Z : X.IsStdZ S c la)
include Z

theorem zker_mul_of_mem_lat (m : u ∈ lat p (n + 1) S) : X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (a * u, y) = X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (a, y) := by
  obtain ⟨g, h⟩ | no := em (∃ g, Tr.Rel S y g); swap
  · rw [Tr.zker_eq_zero_of_not_rel X no, Tr.zker_eq_zero_of_not_rel X no]
  obtain ⟨ι, _, o, r⟩ := Tr.exists_reps isLv_congruence_group (fn_mem b)
  rw [Tr.zker_mul_eq_sum_over_lattice X Z.toZ'.1 (fn_mem b).2.1 r h m, Tr.zetaKernel_eq_sum X Z.toZ'.1 (fn_mem b) r h]
  simp only [fn, QuotientGroup.mk_mul_of_mem _ (Lat.part_mem _)]

theorem weight_lat (w : (SubspaceFlagVertex K (n + 1) → Set (GA K (n + 1))) → ℤ) (m : u ∈ lat p (n + 1) S) :
    w (X.zetaLattice S (cong p K (n + 1)) · (a * u, y)) • X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (a * u, y) =
      w (X.zetaLattice S (cong p K (n + 1)) · (a, y)) • X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (a, y) := by
  obtain ⟨g, h⟩ | no := em (∃ g, Tr.Rel S y g)
  · simp only [zker_mul_of_mem_lat b Z m, zlat_mul_of_mem_lat X h m]
  · simp only [Tr.zker_eq_zero_of_not_rel X no, smul_zero]

theorem ex_smul_kk (w : (SubspaceFlagVertex K (n + 1) → Set (GA K (n + 1))) → ℤ) : ex (fun z : space p n S θ => w (ll X · z) • kk X la b z) a y =
    w (X.zetaLattice S (cong p K (n + 1)) · (a, y)) • X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (a, y) :=
  ex_out (fun a y => w (X.zetaLattice S (cong p K (n + 1)) · (a, y)) • X.zetaKernel S (cong p K (n + 1)) stdTest la (fn b) (a, y)) (fun _ m => weight_lat b Z w m.1)
    fun no => by rw [Tr.zker_eq_zero_of_not_rel X fun ⟨g, h⟩ => no ⟨_, mul_eH_eq_of_rel (h.mul a)⟩, smul_zero]

theorem isPull (ch : (p : R) = 0) (hθ : IsTheta S θ) : (fib K (n + 1) (n + 1)).IsPull X.latAct X.good (base n R X S)
    ((above (base n R X S) (fib K (n + 1) (n + 1))).sys (fun γ => ((rep R _ (space p n S θ) R).comp ((X.emb (N := n + 1)).prodMap (X.emb (N := n + 1)))) γ) (schwartzFunctions₂ R _))
    (fun γ z => (X.emb.prodMap X.emb) γ • z) (kk X la) (ll X) := by
  have T := Z.isTransfer (π := (⊤ : Submodule R (_ → R))) (A := .univ) subset_rfl fun _ _ _ _ => trivial
  have mv (γ : GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) (z : space p n S θ) : ∃ u ∈ lat p (n + 1) S,
      ((X.emb.prodMap X.emb γ • z).1.1.out, (X.emb.prodMap X.emb γ • z).1.2) = (X.emb γ.1 * z.1.1.out * u, X.mvMat γ z.1.2) := by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (hyperplaneStabiliser p n S θ) (X.emb γ.1 * z.1.1.out)
    refine ⟨u, u.2.1, ?_⟩
    rw [← e, val_smul, ← smul_eq_mul (X.emb γ.1), MulAction.Quotient.mk_smul_out]; rfl
  refine ⟨valid_base X, Fn.valid_sys (valid_over (X.isFund _ _).valid (valid_base X))
      fun γ κ m => IsSch.precomp m (Homeomorph.smul (X.emb.prodMap X.emb γ)⁻¹).isClosedEmbedding,
    fun _ => rfl, fun _ => by rw [map_one, one_smul], fun _ _ _ => by rw [map_mul, smul_smul], fun γ z => ⟨.refl _ _, fun κ => congrArg κ (inv_smul_smul _ z)⟩,
    fun s ne => .of_comb fun r a _ b _ => funext fun z => congrFun ((T.lin s ne).comb r (fn_mem a) (fn_mem b)) (z.1.1.out, z.1.2), fun γ j b _ => funext fun z => ?_,
    fun j b _ z ne => (T.lat j _ (fn_mem b) _ ne).imp_right fun h γ => ?_, fun s ne b _ => (T.fin s ne _ (fn_mem b)).imp fun _ h z => h (z.1.1.out, z.1.2),
    fun s b _ l r ne ok le => Fn.mem_sub.2 ⟨?_, fun _ => ok⟩, fun s b _ l r _ _ _ h => Fn.mem_null.2 fun ne => h.resolve_right fun (z : b = 0) => ne ?_⟩
  · obtain ⟨u, m, e⟩ := mv γ⁻¹ z
    refine .trans ?_ (congrFun (T.eqv γ.1 γ.2 j _ (fn_mem b)) (z.1.1.out, z.1.2))
    rw [Side.corr_ρ, orientation_eq_one ch, one_smul, Fib.sys_ρ, MonoidHom.comp_apply, rep_apply, ← map_inv, kk, e, zker_mul_of_mem_lat b Z m]; rfl
  · obtain ⟨u, m, e⟩ := mv γ z
    obtain ⟨g, r⟩ := Tr.rel_of_ne X ne
    rw [ll, e, zlat_mul_of_mem_lat X (r.mv X γ) m]; exact h γ.1 γ.2
  · obtain ⟨h, m, e⟩ : ∃ h ∈ schwartzTensor (Mat K (n + 1) (n + 1)) (coef S (cong p K (n + 1)) (⊤ : Submodule R (_ → R))),
        ∀ a y, ex ({z : space p n S θ | s.map (ll X · z) = l}.indicator (kk X la b)) a y = h (a, y) := by
      refine ⟨_, T.sub s (by rintro rfl; simp [ne] at le) _ (fn_mem b) l, fun a y => ?_⟩
      refine .trans (congrArg (ex · a y) (funext fun z => ?_)) ((ex_smul_kk (θ := θ) b Z fun ℓ => if s.map ℓ = l then 1 else 0).trans ?_) <;>
        simp only [Set.indicator_apply, Set.mem_setOf, ite_smul, one_smul, zero_smul]
    obtain ⟨sc, co⟩ := mem_schwartzTensor.1 m
    choose! C cp su using fun f (m : f ∈ coef S (cong p K (n + 1)) (⊤ : Submodule R (_ → R))) => m.2.2.2
    refine mem_schwartzFunctions_of_compact_support hθ ((IsLocallyConstant.iff_eventually_eq _).2 fun ⟨a, y⟩ => ?_) (sc.finite.isCompact_biUnion (Set.forall_mem_range.2 fun y => cp _ (co y))) sc.2 fun a y ne => ?_
    · exact (((coef_smooth (co y)).eventually_eq a).prod_nhds (sc.1.eventually_eq y)).mono fun z k => by rw [e, e]; exact (congrFun k.2 _).trans k.1
    rw [e] at ne
    refine ⟨subset_tsupport _ fun z => ne (congrFun z a), a⁻¹ * part Sᶜ a, by simp [Lat.mem, part_part], ?_⟩
    rw [mul_inv_cancel_left]
    exact Set.mem_biUnion ⟨y, rfl⟩ (not_not.1 (mt (su _ (co y) a) ne))
  · ext; simp [z, kk, fn, Side.zetaKernel]

theorem IsFrame.kill [Fintype S] {E s} (F : IsFrame (p := p) (n := n) (S := S) (θ := θ) E s) (ch : (p : R) = 0) (k : KillsJ S la)
    (h : ∀ v : S, v.1.adicCompletion K) (ne : ∀ v, h v ≠ 0) (z) : E.δ R .univ h (kk X la b) z = 0 := by
  obtain ⟨t, e⟩ := exists_idele Z.lev.finite h ne
  obtain ⟨t, rfl⟩ : ∃ g : GA K 1, g.det = t := ⟨Cx.diag fun _ => t, by simp [det_diag]⟩
  have this (T : Finset S) : ∃ w : GA K (n + 1), part Sᶜ w = 1 ∧ X.cls w = part (Subtype.val '' (T : Set S)) (X.cls t) ∧
      ∀ i, (E.sc (@Finset.piecewise _ _ T h 1 i) z).1 = (z.1.1, w.val * z.1.2) := by
    refine ⟨s z * dU n S (GeneralLinearGroup.det (part (Subtype.val '' (T : Set S)) t)) * (s z)⁻¹, by simp [dU_det_eq_part_levi, part_part], ?_, fun i => ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, dU_det_eq_part_levi, cls_part, cls_levi, map_one, one_mul, cls_part, part_part, Set.inter_eq_right.2 (Subtype.coe_image_subset _ _)]
    · rw [Units.val_mul, Units.val_mul, val_diagonalUnit₂, ← F.sc]
      refine congrArg (fun h => (E.sc h z).1) (funext fun v => ?_)
      rw [det_part, ev_part, ← e]
      by_cases m : v ∈ T <;> simp [m]
  choose w off cls val using this
  simp only [Lines.δ_apply, kk, val]
  generalize z.1.1.out = a
  obtain ⟨g, h⟩ | no := em (∃ g, Tr.Rel S z.1.2 g); swap
  · exact Finset.sum_eq_zero fun T _ => by rw [Tr.zker_eq_zero_of_not_rel X fun ⟨g, h⟩ => no ⟨(w T)⁻¹ * g, by simpa using h.left (w T)⁻¹⟩, mul_zero]
  obtain ⟨ι, _, o, r⟩ := Tr.exists_reps isLv_congruence_group (fn_mem b)
  have e (T) := Tr.zetaKernel_eq_sum (a := a) X Z.toZ'.1 (fn_mem b) r (h.left (w T))
  simp only [e, Finset.mul_sum, fn, mk_mix]
  refine Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => ?_)
  have this (T) : mix S (w T * g * a, o i) = w T * mix S (g * a, o i) := (Tr.eq_iff S).2 (by simp only [Tr.part_mix, Tr.part_mix', map_mul, off, mul_assoc, one_mul, and_self])
  simp only [this]
  generalize mix S (g * a, o i) = x
  have this (T) : (w T * x)⁻¹.val * ((w T).val * z.1.2) = x⁻¹.val * z.1.2 := by simp [mul_assoc]
  simp only [Tr.wt, this, orientation_eq_one ch, mul_one, smul_eq_mul]
  simp only [← mul_assoc, ← Finset.sum_mul]
  refine mul_eq_zero_of_left (mul_eq_zero_of_left (.trans ?_ (k (X.cls a / X.cls x) (X.cls t)⁻¹)) _) _
  rw [show 𝒫 S = Set.range fun T : Finset S => (Subtype.val '' (T : Set S) : Set (Pl K)) from Set.ext fun T =>
      ⟨fun le => ⟨Finset.univ.filter fun v : S => v.1 ∈ T, by ext; simpa using @le _⟩, fun ⟨_, e⟩ => e ▸ Subtype.coe_image_subset _ _⟩,
    finsum_mem_range fun _ _ e => Finset.coe_injective (Set.image_val_injective e), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr (by ext; simp) fun T _ => ?_
  rw [Set.ncard_image_of_injective _ Subtype.val_injective]
  simp [cls, div_eq_mul_inv, mul_assoc]

variable {σ : Representation R (Multiplicative (ZMod q)) (space p n S θ → R)} (hθ : IsTheta S θ) (spec : ∀ h κ a y, ex (σ (θ h)⁻¹ κ) a y = ex κ (a * dU n S h) y)
  (w : (SubspaceFlagVertex K (n + 1) → Set (GA K (n + 1))) → ℤ)
include hθ spec

theorem deck_smul_kk_eq (g) : σ g (fun z => w (ll X · z) • kk X la b z) = fun z => w (ll X · z) • kk X la b z := by
  obtain ⟨h, -, e⟩ := hθ.surj g⁻¹
  exact ex_ext fun a y => by rw [← inv_inv g, ← e, spec, ex_smul_kk b Z, ex_smul_kk b Z, weight_lat b Z w (dU_mem_lat h)]

theorem pair_zetaKernel (H : Hyp n R X S) {f} (fl : Flat p S f) (m : GA K (n + 1) ⧸ lat p (n + 1) S) {π : Submodule R _} (hf : f ∈ coef S (cong p K (n + 1)) π) (z) :
    pair σ H m f (fun z => w (ll X · z) • kk X la (.single m 1) z) z = (∑ g, MonoidAlgebra.of R _ g : Cyc R q) •
      H.upW q (w (X.zetaLattice S (cong p K (n + 1)) · z) • X.zetaKernel S (cong p K (n + 1)) stdTest la (fun x => if m.out⁻¹ * x ∈ lat p (n + 1) S then f x else 0) z) := by
  obtain ⟨a, y⟩ := z
  simp only [pair_apply, kernelPairingValue_apply, deck_smul_kk_eq _ Z hθ spec, ex_smul_kk _ Z]
  rw [← Finset.smul_sum, smul_assoc, smul_comm, ← up_smul, smul_assoc]
  refine congrArg (fun x => (_ : Cyc R q) • H.upW q ((_ : ℤ) • x)) ?_
  obtain ⟨g, h⟩ | no := em (∃ g, Tr.Rel S y g); swap
  · simp only [Tr.zker_eq_zero_of_not_rel X no, zero_smul]
  have e := (mk_mix (p := p) (S := S) (g * a) m.out).trans m.out_eq
  rw [Tr.zetaKernel_eq_sum (o := fun _ : Unit => m.out) X Z.toZ'.1 (fn_mem _) ⟨fun _ _ _ => rfl, fun x ne => ⟨(), (QuotientGroup.eq (s := lat p (n + 1) S)).1
      (m.out_eq.trans (Finsupp.single_apply_ne_zero.1 ne).1.symm)⟩⟩ h,
    Tr.zetaKernel_eq_sum (o := fun _ : Unit => m.out) X Z.toZ'.1 (Lat.cut_mem hf _) ⟨fun _ _ _ => rfl, fun x ne => ⟨(), (ite_ne_right_iff.1 ne).1⟩⟩ h,
    fl.ft_eq_of_sameFirstColumns e (mul_eH_eq_of_rel ((h.mul a).congr Tr.part_mix.symm))]
  simp only [Fintype.sum_unique, fn, e, ← QuotientGroup.eq, QuotientGroup.out_eq', if_true, Finsupp.single_eq_same, smul_eq_mul, mul_one]

end ArtinAllFields.Zeta.Pol
