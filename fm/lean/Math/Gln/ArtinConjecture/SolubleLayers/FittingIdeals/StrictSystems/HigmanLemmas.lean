import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.HigmanCriterion
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Identity
noncomputable section
namespace ArtinSoluble.R.Higman
open TensorProduct Function
set_option linter.unusedSectionVars false
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
variable {A H M K Q V : Type} [CommRing A] [Group H] [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K]
  [AddCommGroup Q] [Module A Q] [AddCommGroup V] {p : ℕ} [Fact p.Prime] {N : Subgroup H} [N.Normal] [N.FiniteIndex]
  {ρ : Representation A H M} {ρK : Representation A H K} {ρQ : Representation A H Q}

theorem gen_inv (hM : ∀ x : M, p • x = 0) (hV : ∀ x : V, p • x = 0) (f : M →+ V) :
    ∃ g : V →+ M, ∀ x, f (g (f x)) = f x := by
  have := AddCommGroup.zmodModule hM; have := AddCommGroup.zmodModule hV
  let F := f.toZModLinearMap p
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨g, rfl⟩ := s.exists_extend
  exact ⟨g.toAddMonoidHom, fun x => congrArg Subtype.val (LinearMap.congr_fun hs ⟨f x, x, rfl⟩)⟩

theorem separate (hV : ∀ x : V, p • x = 0) {x : V} (h : ∀ l : V →+ ZMod p, l x = 0) : x = 0 := by
  have := AddCommGroup.zmodModule hV
  exact (Module.forall_dual_apply_eq_zero_iff (ZMod p) x).1 fun l => h l.toAddMonoidHom

theorem extend (hV : ∀ x : V, p • x = 0) (i : K →+ M) (pure : ∀ x m, i x = p • m → ∃ y, x = p • y) (f : K →+ V) :
    ∃ g : M →+ V, ∀ x, g (i x) = f x := by
  let B : AddSubgroup (M × V) := ((i.prod (-f)).coprod (p • AddMonoidHom.inl M V)).range
  let j : V →+ (M × V) ⧸ B := (QuotientAddGroup.mk' B).comp (.inr M V)
  have hj : Injective j := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨⟨x, m⟩, e⟩ := (QuotientAddGroup.eq_zero_iff _).1 hv
    obtain ⟨e₁, e₂⟩ : i x + p • m = 0 ∧ -f x = v := by simpa using e
    obtain ⟨y, rfl⟩ := pure x (-m) (by simpa [eq_neg_iff_add_eq_zero] using e₁)
    simp [← e₂, hV]
  obtain ⟨g, hg⟩ := gen_inv hV (fun z => by
    obtain ⟨⟨m, v⟩, rfl⟩ := QuotientAddGroup.mk'_surjective B z
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨(0, m), by simp [hV]⟩) j
  refine ⟨g.comp ((QuotientAddGroup.mk' B).comp (.inl M V)), fun x => (congrArg g ?_).trans (hj (hg _))⟩
  exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨(x, 0), by simp⟩

theorem factor {i : K →ₗ[A] M} {π : M →ₗ[A] Q} (ex : Exact i π) (surj : Surjective π) (f : M →+ V)
    (h : ∀ x, f (i x) = 0) : ∃ g : Q →+ V, ∀ x, g (π x) = f x :=
  ⟨_, π.toAddMonoidHom.liftOfRightInverse_comp_apply _ (rightInverse_surjInv surj)
    ⟨f, fun x hx => by obtain ⟨y, rfl⟩ := (ex x).1 hx; exact h y⟩⟩

theorem pure_of_torsionFree {i : K →ₗ[A] M} {π : M →ₗ[A] Q} (inj : Injective i) (ex : Exact i π)
    (tf : ∀ x : Q, p • x = 0 → x = 0) (x m) (e : i x = p • m) : ∃ y, x = p • y := by
  obtain ⟨y, rfl⟩ := (ex m).1 (tf _ (by rw [← map_nsmul, ← e, ex.apply_apply_eq_zero]))
  exact ⟨y, inj (by simpa using e)⟩

theorem congr_mk {X : Type} (F : H → X) (hF : ∀ g, ∀ n ∈ N, F (g * n) = F g) {a b : H} (e : (a : H ⧸ N) = b) :
    F a = F b := by simpa using (hF a _ (QuotientGroup.eq.1 e)).symm

theorem sum_left (F : H → V) (hF : ∀ g, ∀ n ∈ N, F (g * n) = F g) (g : H) :
    ∑ q : H ⧸ N, F (g * q.out) = ∑ q : H ⧸ N, F q.out :=
  Fintype.sum_equiv (Equiv.mulLeft (g : H ⧸ N)) _ _ fun q => congr_mk F hF (by simp)

variable (N ρ) in
def norm : M →ₗ[A] M := ∑ q : H ⧸ N, ρ q.out
theorem norm_apply (x) : norm N ρ x = ∑ q : H ⧸ N, ρ q.out x := by simp [norm]

section
variable (fix : ∀ g ∈ N, ∀ x, ρ g x = x)
include fix
theorem rho_congr {a b : H} (e : (a : H ⧸ N) = b) (x) : ρ a x = ρ b x :=
  congr_mk (ρ · x) (fun g n hn => by simp [fix n hn]) e
theorem norm_inv (x) : ∑ q : H ⧸ N, ρ q.out⁻¹ x = norm N ρ x := by
  rw [norm_apply]; exact Fintype.sum_equiv (Equiv.inv _) _ _ fun q => rho_congr fix (by simp) x
theorem norm_rho (g x) : norm N ρ (ρ g x) = norm N ρ x := by
  simp only [norm_apply]
  exact Fintype.sum_equiv (Equiv.mulRight (g : H ⧸ N)) _ _ fun q => by
    rw [← Module.End.mul_apply, ← map_mul]; exact rho_congr fix (by simp) x
theorem rho_norm (g x) : ρ g (norm N ρ x) = norm N ρ x := by
  simpa [norm_apply] using sum_left (N := N) (ρ · x) (fun g n hn => by simp [fix n hn]) g

theorem exists_trace [DistribMulAction H V] (fV : ∀ g ∈ N, ∀ v : V, g • v = v) (θ : M →+ V) :
    ∃ T : M →+ V, (∀ x, T x = ∑ q : H ⧸ N, q.out • θ (ρ q.out⁻¹ x)) ∧ ∀ g x, T (ρ g x) = g • T x := by
  refine ⟨.mk' (fun x => ∑ q : H ⧸ N, q.out • θ (ρ q.out⁻¹ x)) (by simp [Finset.sum_add_distrib]), fun _ => rfl,
    fun g x => ?_⟩
  simpa [Finset.smul_sum, mul_smul] using (sum_left (N := N) (fun a => a • θ (ρ a⁻¹ (ρ g x)))
    (fun a n hn => by simp [mul_smul, fV n hn, fix _ (inv_mem hn)]) g).symm

theorem exists_trace' (fQ : ∀ g ∈ N, ∀ v, ρQ g v = v) (θ : M →+ Q) :
    ∃ T : M →+ Q, (∀ x, T x = ∑ q : H ⧸ N, ρQ q.out (θ (ρ q.out⁻¹ x))) ∧ ∀ g x, T (ρ g x) = ρQ g (T x) :=
  letI := DistribMulAction.compHom Q ρQ
  exists_trace fix fQ θ
end

theorem out' (h : InducedMod p N ρ) (hQ : ∀ v : Q, p • v = 0) (fQ : ∀ g ∈ N, ∀ v, ρQ g v = v) (f : M →+ Q)
    (hf : ∀ g x, f (ρ g x) = ρQ g (f x)) : ∃ θ : M →+ Q, ∀ x, ∑ q : H ⧸ N, ρQ q.out (θ (ρ q.out⁻¹ x)) = f x := by
  let := DistribMulAction.compHom Q ρQ
  have := h.out Q hQ fQ f hf
  simp only [finsum_eq_sum_of_fintype] at this
  exact this

theorem induced_of_killed (h : InducedMod p N ρ) (hM : ∀ v : M, p • v = 0) : Induced N ρ :=
  ⟨h.fix, by simpa [finsum_eq_sum_of_fintype] using out' h hM h.fix (.id M) fun _ _ => rfl⟩

theorem reduction (h : InducedMod p N ρ) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module A W) (σ : Representation A H W)
    (m : M →ₗ[A] W) (θ : M →+ W), Surjective m ∧ Exact (p • LinearMap.id : M →ₗ[A] M) m ∧ (∀ w : W, p • w = 0) ∧
    (∀ g x, σ g (m x) = m (ρ g x)) ∧ (∀ g ∈ N, ∀ v, σ g v = v) ∧ ∀ x, ∑ q : H ⧸ N, σ q.out (θ (ρ q.out⁻¹ x)) = m x := by
  let B := LinearMap.range (p • LinearMap.id : M →ₗ[A] M)
  let σ := ρ.quotient B (by rintro g _ ⟨x, rfl⟩; exact ⟨ρ g x, by simp⟩)
  have k : ∀ w : M ⧸ B, p • w = 0 := B.mkQ_surjective.forall.2 fun x => by
    rw [← map_nsmul]; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  have f : ∀ g ∈ N, ∀ v, σ g v = v := fun g hg => B.mkQ_surjective.forall.2 fun x => congrArg B.mkQ (h.fix g hg x)
  obtain ⟨θ, hθ⟩ := out' h k f B.mkQ.toAddMonoidHom fun _ _ => rfl
  exact ⟨M ⧸ B, _, _, σ, B.mkQ, θ, B.mkQ_surjective, LinearMap.exact_map_mkQ_range _, k, fun _ _ => rfl, f, hθ⟩

theorem quotient (hK : InducedMod p N ρK) (h : InducedMod p N ρ) (i : K →ₗ[A] M) (π : M →ₗ[A] Q)
    (hi : ∀ g x, i (ρK g x) = ρ g (i x)) (hπ : ∀ g x, π (ρ g x) = ρQ g (π x))
    (pure : ∀ x m, i x = p • m → ∃ y, x = p • y) (ex : Exact i π) (surj : Surjective π) : InducedMod p N ρQ := by
  refine ⟨fun g hg => surj.forall.2 fun x => by rw [← hπ, h.fix g hg], fun V _ _ hV fV f hf => ?_⟩
  obtain ⟨θ, hθ⟩ := h.out V hV fV (f.comp π.toAddMonoidHom) (by simp [hπ, hf])
  obtain ⟨W, _, _, σ, m, θ₀, sm, em, hW, hm, fW, h₀⟩ := reduction hK
  obtain ⟨θ₁, h₁⟩ := extend hW i.toAddMonoidHom pure θ₀
  obtain ⟨T, hT, eT⟩ := exists_trace' h.fix fW θ₁
  obtain ⟨θ₂, h₂⟩ := factor em sm (θ.comp i.toAddMonoidHom) fun x => (map_nsmul _ p x).trans (hV _)
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, finsum_eq_sum_of_fintype] at hθ h₁ h₂ ⊢
  have Ti : ∀ x, T (i x) = m x := fun x => by simp only [hT, ← hi, h₁, h₀]
  obtain ⟨θ₃, h₃⟩ := factor ex surj (θ - θ₂.comp T) (by simp [Ti, h₂])
  refine ⟨θ₃, surj.forall.2 fun x => ?_⟩
  obtain ⟨y, hy⟩ := sm (T x)
  simp only [← hπ, h₃]
  simp [eT, ← hy, hm, h₂, hi, smul_sub, hθ, ex.apply_apply_eq_zero]

theorem exists_norm (hp : IsPGroup p (H ⧸ N)) (h : InducedMod p N ρ) (tf : ∀ x : M, p • x = 0 → x = 0) (x : M)
    (hx : ∀ g, ρ g x = x) : ∃ y, norm N ρ y = x := by
  obtain ⟨W, _, _, σ, m, θ, sm, em, -, hm, -, h₀⟩ := reduction h
  have key : ∀ n : ℕ, ∃ y z, (∀ g, ρ g z = z) ∧ norm N ρ y + p ^ n • z = x := by
    intro n
    induction n with
    | zero => exact ⟨0, x, hx, by simp⟩
    | succ n ih =>
      obtain ⟨y, z, hz, e⟩ := ih
      obtain ⟨y', hy⟩ := sm (θ z)
      obtain ⟨z', e'⟩ := (em (z - norm N ρ y')).1 (by rw [map_sub, ← h₀ z]; simp [hz, ← hy, hm, norm_apply])
      change p • z' = _ at e'
      refine ⟨y + p ^ n • y', z', fun g => sub_eq_zero.1 (tf _ ?_), ?_⟩
      · rw [smul_sub, ← map_nsmul, e']; simp [hz, rho_norm h.fix]
      · rw [pow_succ, mul_smul, e', ← e]; simp [smul_sub]
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  obtain ⟨y, z, hz, rfl⟩ := key n
  exact ⟨y + z, by rw [map_add, norm_apply z, ← hn]; simp [hz]⟩

variable (p ρ) in
def Null (x : M) : Prop := ∀ l : M →+ ZMod p, (∀ g y, l (ρ g y) = l y) → l x = 0

theorem null_of_norm (h : InducedMod p N ρ) {x : M} (hx : norm N ρ x = 0) : Null p ρ x := fun l hl => by
  let : DistribMulAction H (ZMod p) := .compHom _ (1 : H →* ℕ)
  have t : ∀ (g : H) (v : ZMod p), g • v = v := fun _ v => one_smul ℕ v
  obtain ⟨θ, hθ⟩ := h.out (ZMod p) (by simp) (fun g _ => t g) l (by simp [t, hl])
  simp only [← hθ, finsum_eq_sum_of_fintype, t, ← map_sum, norm_inv h.fix, hx, map_zero]

theorem induced_of_null (hp : IsPGroup p (H ⧸ N)) (fix : ∀ g ∈ N, ∀ x, ρ g x = x) (hM : ∀ x : M, p • x = 0)
    (h : ∀ x, norm N ρ x = 0 → Null p ρ x) : Induced N ρ := by
  obtain ⟨θ, hθ⟩ := gen_inv hM hM (norm N ρ).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at hθ
  obtain ⟨T, hT, eT⟩ := exists_trace' fix fix θ
  have nul : ∀ x, Null p ρ (x - T x) := fun x l hl => by
    rw [← h (x - θ (norm N ρ x)) (by simp [hθ]) l hl, ← norm_inv fix]; simp [hT, hl]
  have key : ∀ k, ∃ S θ' : M →+ M, (∀ g x, S (ρ g x) = ρ g (S x)) ∧
      (∀ x, ∑ q : H ⧸ N, ρ q.out (θ' (ρ q.out⁻¹ x)) = x - S x) ∧
      ∀ l : M →+ ZMod p, (∀ w, Cube.Killed k fun q : H ⧸ N => l (ρ q.out w)) → ∀ x, l (S x) = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨.id M, 0, by simp, by simp, fun l hl x => ?_⟩
      simpa using hl (ρ (1 : H ⧸ N).out⁻¹ x) 1
    | succ k ih =>
      obtain ⟨S, θ', eS, tS, kS⟩ := ih
      refine ⟨S.comp (.id M - T), θ' + S.comp θ, by simp [eS, eT], fun x => ?_,
        fun l hl x => nul x (l.comp S) fun g y => ?_⟩
      · simp [Finset.sum_add_distrib, tS, hT, eS]; abel
      · have := kS (l - l.comp (ρ g).toAddMonoidHom) (fun w => by
          have e : ∀ q : H ⧸ N, ρ ((g : H ⧸ N) * q).out w = ρ (g * q.out) w := fun q => rho_congr fix (by simp) w
          simpa [e] using hl w (g : H ⧸ N)) y
        simpa [eS] using (sub_eq_zero.1 this).symm
  obtain ⟨n, hn⟩ : ∃ n, ∀ θ : H ⧸ N → ZMod p, Cube.Killed n θ := by
    have := Cube.exists_killed hp 1; rwa [pow_one] at this
  obtain ⟨S, θ', -, tS, kS⟩ := key n
  exact ⟨fix, θ', fun x => by
    rw [finsum_eq_sum_of_fintype, tS, separate hM fun l => kS l (fun _ => hn _) x, sub_zero]⟩

theorem mod (h : Induced N ρ) : InducedMod p N ρ := ⟨h.fix, fun V _ _ _ _ f hf => by
  obtain ⟨θ, hθ⟩ := h.out
  exact ⟨f.comp θ, fun x => by simpa [finsum_eq_sum_of_fintype, hf] using congrArg f (hθ x)⟩⟩

theorem tensor (h : InducedMod p N ρ) {E : Type} [AddCommGroup E] (e : M ⊗[ℤ] E ≃+ Q)
    (he : ∀ g x a, ρQ g (e (x ⊗ₜ a)) = e (ρ g x ⊗ₜ a)) : InducedMod p N ρQ := by
  refine ⟨fun g hg => e.surjective.forall.2 fun z => ?_, fun V _ _ hV fV f hf => ?_⟩
  · induction z with
    | zero => simp
    | tmul x a => rw [he, h.fix g hg]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨θ, hθ⟩ := h.out (E →+ V) (fun v => by ext; simp [hV]) (fun g hg v => by ext; simp [fV g hg])
    (.mk' (fun x => .mk' (fun a => f (e (x ⊗ₜ a))) (by simp [tmul_add])) (by intros; ext; simp [add_tmul]))
    (fun g x => by ext; simp [← he, hf])
  simp only [finsum_eq_sum_of_fintype] at hθ ⊢
  refine ⟨(liftAddHom (R := ℤ) θ (by simp)).comp e.symm.toAddMonoidHom, e.surjective.forall.2 fun z => ?_⟩
  induction z with
  | zero => simp
  | tmul x a => simpa [he] using DFunLike.congr_fun (hθ x) a
  | add x y hx hy => simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]

variable (ρ) in
def rep (E : Type) [AddCommGroup E] [Module A E] : Representation A H (M ⊗[A] E) where
  toFun g := (ρ g).rTensor E
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
@[simp] theorem rep_apply (E : Type) [AddCommGroup E] [Module A E] (g) : rep ρ E g = (ρ g).rTensor E := rfl

theorem killed (hQ : ∀ e : Q, p • e = 0) (z : M ⊗[A] Q) : p • z = 0 := by
  induction z with
  | zero => simp
  | tmul x a => rw [← tmul_smul, hQ, tmul_zero]
  | add x y hx hy => simp [hx, hy]

theorem null_iff (h : InducedMod p N ρ) (ν : M →ₗ[A] K) (sν : Surjective ν) (iν : ∀ g, ν ∘ₗ ρ g = ν)
    (kν : ∀ x, ν x = 0 → norm N ρ x = 0) (hQ : ∀ e : Q, p • e = 0) (x : M ⊗[A] Q) :
    Null p (rep ρ Q) x ↔ ν.rTensor Q x = 0 := by
  refine ⟨fun n => separate (killed hQ) fun l => n (l.comp (ν.rTensor Q).toAddMonoidHom) fun g y => by
    simp [← LinearMap.rTensor_comp_apply, iν], fun e l hl => ?_⟩
  obtain ⟨z, rfl⟩ := (rTensor_exact Q ν.exact_subtype_ker_map sν x).1 e
  clear e
  induction z with
  | zero => simp
  | tmul x a =>
    exact null_of_norm h (kν x x.2) (l.comp ((mk A M Q).flip a).toAddMonoidHom) fun g y => hl g (y ⊗ₜ a)
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem induced_rep [Module.Flat A M] [Module.Flat A K] (hp : IsPGroup p (H ⧸ N)) (h : InducedMod p N ρ)
    (ν : M →ₗ[A] K) (sν : Surjective ν) (iν : ∀ g, ν ∘ₗ ρ g = ν) (kν : ∀ x, ν x = 0 → norm N ρ x = 0)
    (hQ : ∀ e : Q, p • e = 0) : InducedMod p N (rep ρ Q) := by
  obtain ⟨F, _, _, π, sπ, hF, iF⟩ : ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F) (π : F →ₗ[A] Q),
      Surjective π ∧ (∀ e : F, p • e = 0) ∧ InducedMod p N (rep ρ F) :=
    ⟨A ⊗[ℤ] Q, _, _, (LinearMap.id : Q →ₗ[ℤ] Q).liftBaseChange A, fun e => ⟨1 ⊗ₜ e, by simp⟩, killed hQ,
      tensor h (AlgebraTensorModule.cancelBaseChange ℤ A A M Q).symm.toAddEquiv fun _ _ _ => rfl⟩
  obtain ⟨E, _, _, j, ij, ex⟩ : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module A E) (j : E →ₗ[A] F),
      Injective j ∧ Exact j π := ⟨LinearMap.ker π, _, _, _, Subtype.val_injective, π.exact_subtype_ker_map⟩
  have hE : ∀ e : E, p • e = 0 := fun e => ij (by simp [hF])
  have comm : ∀ {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z]
      [Module A Z] (f : X →ₗ[A] Y) (g : M →ₗ[A] Z) (x), f.lTensor Z (g.rTensor X x) = g.rTensor Y (f.lTensor M x) := by
    intros; simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have iE : Induced N (rep ρ E) := by
    refine induced_of_null hp (fun g hg x => by simp [show ρ g = .id from LinearMap.ext (h.fix g hg)]) (killed hE)
      fun x hx => (null_iff h ν sν iν kν hE x).2 (Module.Flat.lTensor_preserves_injective_linearMap j ij ?_)
    rw [comm, map_zero, ← null_iff h ν sν iν kν hF]
    refine null_of_norm iF ?_
    simpa only [norm_apply, map_sum, rep_apply, comm, map_zero] using congrArg (j.lTensor M) hx
  exact quotient (mod iE) iF (j.lTensor M) (π.lTensor M) (fun g => comm j (ρ g)) (fun g => comm π (ρ g))
    (fun x m e => ⟨0, Module.Flat.lTensor_preserves_injective_linearMap j ij (by simp [e, killed hF])⟩)
    (lTensor_exact M ex sπ) (LinearMap.lTensor_surjective M sπ)

theorem coboundary (h : Induced N ρ) (c : H → M) (c0 : ∀ g ∈ N, c g = 0) (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) :
    ∃ x, ∀ g, c g = ρ g x - x := by
  obtain ⟨θ, hθ⟩ := h.out
  simp only [finsum_eq_sum_of_fintype] at hθ
  refine ⟨-∑ q : H ⧸ N, ρ q.out (θ (ρ q.out⁻¹ (c q.out))), fun g => ?_⟩
  have := sum_left (N := N) (fun a => ρ a (θ (ρ a⁻¹ (c a - c g))))
    (fun a n hn => by simp [hc, c0 n hn, h.fix n hn, h.fix _ (inv_mem hn)]) g
  simp only [hc, add_sub_cancel_left] at this
  simp [hθ] at this
  simp [this]

end ArtinSoluble.R.Higman
