import Gln.ArtinConjecture.AllFields.Complexes.Boundary.CoefficientSystems
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.SmoothFamilies
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaPairing
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.LeviCoefficients
import Gln.ArtinConjecture.AllFields.Chains.CorrespondenceProduct
import Gln.ArtinConjecture.AllFields.Chains.CrossProduct
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LeviKunneth
open Ch ArtinAllFields.Cx Lc Filter Function
open Zeta (Hyp)
open Box (firstComponents secondComponents)
variable {p n : ℕ} [Fact p.Prime] {K R W ι : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] [Fintype ι]
  (X : Side p K) (S' : Set (Pl K))

variable (n) in
abbrev scal := (ZetaPairing.scal n X S').prod (ZetaPairing.scal 1 X S') (leviAct X) fun _ _ => rfl

def pt (z : LA n K × LeviMatrix₅ n K) : LA n K := (ZetaPairing.pt S' (firstComponents z), ZetaPairing.pt S' (secondComponents z))

abbrev pair (la : (Af K)ˣ → (Af K)ˣ → R) (h : LA n K → W) := ZetaPairing.mulAt R (pt S') (leviKer X S' la h)

variable (n K R W) in
def bx : (Pt n n K → W) →ₗ[R] (Pt 1 1 K → R) →ₗ[R] LA n K × LeviMatrix₅ n K → W := (End.box R W _ _).compr₂ (.funLeft R W Box.swap)

theorem boxProduct_apply₂ (a b z) : bx n K R W a b z = b (secondComponents z) • a (firstComponents z) := rfl

variable (n R W) in
def rep : Representation R ((GeneralLinearOver K n × GeneralLinearOver K 1) × GeneralLinearOver K n × GeneralLinearOver K 1) (LA n K × LeviMatrix₅ n K → W) where
  toFun γ := (X.orientationGenerator R (X.emb γ.1.2) (X.emb γ.2.2) * X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1)) •
    LinearMap.funLeft R W fun z => Box.swap (X.mv (firstComponents γ)⁻¹ (firstComponents z), X.mv (secondComponents γ)⁻¹ (secondComponents z))
  map_one' := by ext; simp [Side.orientationGenerator, firstComponents, secondComponents, Prod.mk_one_one, Tr.mv_one, Box.swap]
  map_mul' γ δ := by
    have k {N} (a b c e : GA K N) : X.orientationGenerator R (a * b) (c * e) = X.orientationGenerator R a c * X.orientationGenerator R b e := by simp only [Side.orientationGenerator, map_mul, mul_pow, mul_div_mul_comm, Units.val_mul]
    ext; simp [k, show firstComponents (γ * δ) = firstComponents γ * firstComponents δ from rfl, show secondComponents (γ * δ) = secondComponents γ * secondComponents δ from rfl, Tr.mv_mul]; module

def push (cL : LeviKernel₃ n K R) (r : List ((FibreVertex₂ K n × FibreVertex₂ K 1) × SubspaceFlagVertex K n × SubspaceFlagVertex K 1)) (k : LA n K × LeviMatrix₅ n K → W) (a : LA n K) : W :=
  integ (cL (r.map leviPair)) fun y => k (a, y)

variable {X S'} {S : Set (Pl K)} (H : Hyp n R X S) (χ : (Af K)ˣ →* Rˣ)

abbrev corr := Box.sys (X.corr n (coef S (cong p K n) H.π) (X.allow S H.𝓘)) (X.corr 1 (X.ps R S fun _ : Fin 1 => χ) .univ) (bx n K R H.W) (rep n R H.W X)

variable (S') in
def pull (f : LeviFamily₂ n K) (la : (Af K)ˣ → (Af K)ˣ → R) := Sys.pairing ((scal n X S').sys (leviFib n K) (LeviSystem H χ)) (LeviSystem H χ) (corr H χ) (pair X S' la)
  ((scal n X S').lift _ _ (dimX K n + dimX K 1) f (Prod.map Vx.g Vx.g) · 1)

theorem rep_boxProduct {𝒮 𝒮' A A'} (γ a b) : rep n R W X γ (bx n K R W a b) = bx n K R W ((X.corr (R := R) n 𝒮 A).ρ (firstComponents γ) a) ((X.corr (R := R) 1 𝒮' A').ρ (secondComponents γ) b) :=
  funext fun _ => smul_smul_smul_comm (_ : R) (_ : R) (_ : R) (_ : W)

theorem valid : (LeviSystem H χ).Valid :=
  have v : H.low.Valid := X.valid_sys
  have w : (X.one S χ).Valid := X.valid_sys
  have u := End.valid_levi (X := X) (S := S) (π := H.π) (χ := χ) (𝓘 := H.𝓘)
  ⟨u.act_one, u.act_mul, u.free, u.lin, u.ρ_one, u.ρ_mul, fun _ _ _ _ => le_rfl, u.null_anti, fun γ _ _ m =>
    Box.span_mem (F := (LeviSystem H χ).ρ γ) ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ m le_top (by
      rintro _ ⟨f, i, g, j, rfl⟩; exact Submodule.subset_span ⟨_, v.sub_act γ.1 [] f i, _, w.sub_act γ.2 [] g j, rfl⟩), u.null_act⟩

theorem box_null {r s a b} (h : a ∈ H.low.null (List.map Prod.fst r) ∨ b ∈ (X.one S χ).null s) : End.box R H.W _ _ a b ∈ (LeviSystem H χ).null r := fun z m =>
  h.elim (fun h => smul_eq_zero_of_right (b z.2) (h z.1 m)) fun h => smul_eq_zero_of_left (h z.2 fun _ _ => .inr (.inr trivial)) (a z.1)

theorem isCross : Sys.IsCross H.low (X.one S χ) (LeviSystem H χ) id id (End.box R H.W _ _) :=
  ⟨X.valid_sys, X.valid_sys, valid H χ, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ a i b j => Submodule.subset_span ⟨a, i, b, j, rfl⟩,
    fun r _ _ _ _ _ => by rw [List.map_id]; exact box_null H χ⟩

theorem framed : Scal.Framed (LeviSystem H χ) .univ (Prod.map Vx.g Vx.g) := ⟨valid H χ, fun _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ _ _ => trivial⟩

theorem bx_schwartz_of_mem_tests {𝒮 𝒮' a b} (i : a ∈ schwartzTensor (R := R) _ 𝒮) (j : b ∈ schwartzTensor (R := R) _ 𝒮') (m) : IsSch .univ fun y => bx n K R W a b (m, y) :=
  have i := isSch_section_of_mem_tests i m.1
  have j := isSch_section_of_mem_tests j m.2
  ⟨(j.smooth.comp_continuous continuous_snd).comp₂ (i.smooth.comp_continuous continuous_fst) (· • ·), .of_support_subset_isCompact (IsCompact.prod i.compact j.compact)
    fun y (n : b (m.2, y.2) • a (m.1, y.1) ≠ 0) => ⟨subset_closure (right_ne_zero_of_smul n), subset_closure (left_ne_zero_of_smul n)⟩, Set.subset_univ _⟩

theorem isSchwartz_of_mem_leviTotalSystem {r k} (h : k ∈ (corr H χ).sub r) (m) : IsSch .univ fun y => k (m, y) := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, i, b, j, rfl⟩ := h; exact bx_schwartz_of_mem_tests i j m
  | zero => exact .zero
  | add _ _ _ _ a b => exact a.add b
  | smul r _ _ a => exact a.const_smul r

variable {c₁ : Ker n n K R} {c₂ : Ker 1 1 K R}

theorem integ_prodKer (h₁ : X.IsKernel c₁) (h₂ : X.IsKernel c₂) {F : LeviMatrix₅ n K → W} (h : IsSch .univ F) (s) : integ (prodKer c₁ c₂ s) F =
    aw (dimX K 1) (fun t u => integ (c₁ (t.map Prod.fst)) fun a => integ (c₂ (u.map Prod.snd)) fun b => F (a, b)) s :=
  LatticeCount₂.fubini (fun _ => h₂.dist _ trivial) (fun _ _ => .const _) (h₁.dist _ trivial) h

theorem push_boxProduct₂ (h₁ : X.IsKernel c₁) (h₂ : X.IsKernel c₂) {𝒮 𝒮' a b} (i : a ∈ schwartzTensor (R := R) _ 𝒮) (j : b ∈ schwartzTensor (R := R) _ 𝒮') (r) :
    push (prodKer c₁ c₂) r (bx n K R W a b) = aw (dimX K 1) (fun t u => End.box R W _ _ (Cx.push c₁ (t.map firstComponents) a) (Cx.push c₂ (u.map secondComponents) b)) r := by
  ext m
  have k (t u) : (integ (c₁ t) fun x => integ (c₂ u) fun y => bx n K R W a b (m, x, y)) = (integ (c₂ u) fun y => b (m.2, y)) • integ (c₁ t) fun x => a (m.1, x) :=
    .trans (congrArg _ (funext fun x => integ_map (h₂.dist u trivial) (isSch_section_of_mem_tests j m.2) (.toSpanSingleton R W (a (m.1, x)))))
      (integ_smul (h₁.dist t trivial) (isSch_section_of_mem_tests i m.1) _)
  rw [push, integ_prodKer h₁ h₂ (bx_schwartz_of_mem_tests i j m), aw, k]
  simp [aw, End.box, Cx.push, comp_def, leviPair, firstComponents, secondComponents]

variable [NeZero n]

theorem leviTotalSystem_valid₂ : (corr H χ).Valid := Box.valid (X.correspondenceSystem_valid X.valid_sys) (X.correspondenceSystem_valid X.valid_sys) rep_boxProduct

theorem isCocycle (h₁ : X.IsKernel c₁) (h₂ : X.IsKernel c₂) :
    (corr H χ).IsCocycle (LeviSystem H χ) Prod.fst leviForget (dimX K n + dimX K 1) (push (prodKer c₁ c₂)) := by
  have v : H.low.Valid := X.valid_sys
  have w : (X.one S χ).Valid := X.valid_sys
  have k {r k} (h : k ∈ (corr H χ).sub r) (m u) := LatticeCount₂.isSchwartz_integral (fun _ => h₂.dist u trivial) (fun _ _ => .const _) (isSchwartz_of_mem_leviTotalSystem H χ h m)
  refine Box.isCocycle (X.correspondenceSystem_valid v) (X.correspondenceSystem_valid w) rep_boxProduct (X.isCocycle_push v h₁) (X.isCocycle_push w h₂)
    (fun a => by ext; simp [Cx.push, h₁.nil, integ]) (valid H χ) (End.box R H.W _ _) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun r a i b j => ⟨Submodule.subset_span ⟨a, i, b, j, rfl⟩, box_null H χ⟩) (fun s t => ⟨fun a i b j => ?_, fun r a i => ?_⟩) (push_boxProduct₂ h₁ h₂) <;> ext m
  · rw [Pi.add_apply, push, push, push, integ_prodKer h₁ h₂ (isSchwartz_of_mem_leviTotalSystem H χ i m), integ_prodKer h₁ h₂ (isSchwartz_of_mem_leviTotalSystem H χ j m),
      integ_prodKer h₁ h₂ (isSchwartz_of_mem_leviTotalSystem H χ (add_mem i j) m)]
    exact .trans (congrArg (integ _) (funext fun x => integ_add (h₂.dist _ trivial) (LatticeCount₂.isSchwartz_slice₂ (isSchwartz_of_mem_leviTotalSystem H χ i m) x) (LatticeCount₂.isSchwartz_slice₂ (isSchwartz_of_mem_leviTotalSystem H χ j m) x)))
      (integ_add (h₁.dist _ trivial) (k i m _) (k j m _))
  · rw [Pi.smul_apply, push, push, integ_prodKer h₁ h₂ (isSchwartz_of_mem_leviTotalSystem H χ i m), integ_prodKer h₁ h₂ (isSchwartz_of_mem_leviTotalSystem H χ (Submodule.smul_mem _ r i) m)]
    exact .trans (congrArg (integ _) (funext fun x => integ_smul (h₂.dist _ trivial) (LatticeCount₂.isSchwartz_slice₂ (isSchwartz_of_mem_leviTotalSystem H χ i m) x) r))
      (integ_smul (h₁.dist _ trivial) (k i m _) r)

theorem rel_of_ne {la : _ → _ → R} {k : LA n K → W} {z} (h : leviKer X S' la k z ≠ 0) : (∃ g, Tr.Rel S' z.2.1 g) ∧ ∃ g, Tr.Rel S' z.2.2 g :=
  ⟨Tr.rel_of_ne X h, by_contra fun e => h (by simp only [leviKer, Tr.zker_eq_zero_of_not_rel X e]; simp [Side.zetaKernel])⟩

variable {H χ} (h : Ok H χ S')
include h

theorem ker_eq {k} (m : k ∈ lcoef H χ) (z la) : ∀ᶠ E : Finset (GA K n ⧸ (cong p K n).map (part S'ᶜ)) × Finset (GA K 1 ⧸ (cong p K 1).map (part S'ᶜ)) in atTop ×ˢ atTop,
    leviKer X S' la k z = ∑ x ∈ E.1, ∑ y ∈ E.2, (Cv.term (R := R) X S' stdTest 1 z.1.1 z.2.1 x.out *
      (la (X.cls z.1.1 / X.cls x.out) (X.cls z.1.2 / X.cls y.out) * Cv.term X S' stdTest 1 z.1.2 z.2.2 y.out)) • k (x.out, y.out) := by
  refine Eventually.mono (p := fun E => (∀ y, ZetaPairing.KernelTermsIn S' (z.1.1, z.2.1) (k ⟨·, y⟩) E.1) ∧ ∀ x, ZetaPairing.KernelTermsIn S' (z.1.2, z.2.2) (k ⟨x, ·⟩) E.2) ?_ fun E ⟨a, b⟩ => ?_
  · induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨f, i, g, j, rfl⟩ := m
      exact ((ZetaPairing.eventually_atTop_car_of_mem_coef isLv_congruence_group h.le h.lev.finite i (z.1.1, z.2.1)).prod_mk (ZetaPairing.eventually_atTop_car_of_mem_coef isLv_congruence_group h.le h.lev.finite j (z.1.2, z.2.2))).mono
        fun E k => ⟨fun y x n e => smul_eq_zero_of_right (g y) (k.1 x n e), fun y x n e => smul_eq_zero_of_left (k.2 x n e) (f y)⟩
    | zero => simp [ZetaPairing.KernelTermsIn]
    | add _ _ _ _ a b => filter_upwards [a, b]; simp +contextual [ZetaPairing.KernelTermsIn]
    | smul _ _ _ a => filter_upwards [a]; simp +contextual [ZetaPairing.KernelTermsIn]
  simp only [leviKer, (b _).zetaKernel_of_kernelTermsIn]
  rw [ZetaPairing.KernelTermsIn.zetaKernel_of_kernelTermsIn (E := E.1) X fun x n e => Finset.sum_eq_zero fun y _ => smul_eq_zero_of_right _ (a _ x n e)]
  simp only [Finset.smul_sum, smul_smul, Pi.one_apply, one_mul]

theorem ker_lin (la : _ → _ → R) : LinOn (lcoef H χ) (leviKer X S' la) := by
  refine ⟨fun a i b j => funext fun z => ?_, fun r a i => funext fun z => ?_⟩
  · obtain ⟨E, p, q, r⟩ := ((ker_eq h i z la).and ((ker_eq h j z la).and (ker_eq h (add_mem i j) z la))).exists
    simp only [Pi.add_apply, p, q, r, smul_add, Finset.sum_add_distrib]
  · obtain ⟨E, p, q⟩ := ((ker_eq h i z la).and (ker_eq h (Submodule.smul_mem _ r i) z la)).exists
    simp only [Pi.smul_apply, p, q, Finset.smul_sum, smul_comm r]

variable {la₁ la₂ : ι → (Af K)ˣ → R}

theorem pair_box {f g} (i : f ∈ coef S (cong p K n) H.π) (j : g ∈ X.ps R S fun _ : Fin 1 => χ) (ψ ψ') :
    pair X S' (fun x y => ∑ i, la₁ i x * la₂ i y) (End.box R H.W _ _ f g) (End.box R R _ _ ψ ψ') =
      ∑ i, bx n K R H.W (ZetaPairing.pair X S' (la₁ i) f ψ) (ZetaPairing.pair X S' (la₂ i) g ψ') := by
  ext z
  obtain ⟨E, e, a, b⟩ := ((ker_eq h (k := End.box R H.W _ _ f g) (Submodule.subset_span ⟨f, i, g, j, rfl⟩) z fun x y => ∑ i, la₁ i x * la₂ i y).and
    ((ZetaPairing.eventually_atTop_car_of_mem_coef isLv_congruence_group h.le h.lev.finite i (firstComponents z)).prod_mk (ZetaPairing.eventually_atTop_car_of_mem_coef isLv_congruence_group h.le h.lev.finite j (secondComponents z)))).exists
  simp only [Finset.sum_apply, boxProduct_apply₂, ZetaPairing.mulAt_apply, e, a.zetaKernel_of_kernelTermsIn, b.zetaKernel_of_kernelTermsIn, Finset.smul_sum]
  rw [Finset.sum_comm (s := .univ)]; refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [End.box, LinearMap.mk₂_apply, pt, firstComponents, secondComponents, smul_eq_mul]; module

theorem mem_tens {k} (m : k ∈ lcoef H χ) {Z : Set (GA K n)} (z : k ∈ vanish R H.W {a | a.1 ∈ Z}) :
    k ∈ tens (coef S (cong p K n) H.π ⊓ vanish R H.W Z) (X.ps R S fun _ : Fin 1 => χ) := by
  have l := (End.mem_leviSpan h.step.toIsChar).1 m
  obtain ⟨C, c, su⟩ := l.supp
  obtain ⟨T, e⟩ := End.expand (X := X) (S := S) (χ := χ) (g := fun t a => k (a, t)) (fun a t => funext fun x => by simpa [Blk.pm] using l.eqv (x, a) t)
    (fun u m a => funext fun x => by simpa [Blk.pm] using l.inv (1, u) ⟨one_mem _, m⟩ (x, a))
    ⟨_, c.image continuous_snd, fun a n => funext fun x => su _ fun m => n ⟨_, m, rfl⟩⟩
  rw [show k = ∑ c ∈ T, fun a => End.delta X χ c a.2 • k (a.1, part Sᶜ c.out) from funext fun a => by simpa using congrFun (e a.2) a.1]
  refine sum_mem fun c _ => Submodule.subset_span ⟨fun a => k (a, part Sᶜ c.out), ⟨?_, fun a => z (a, _)⟩, _, End.delta_mem h.step.toIsChar c, rfl⟩
  exact Box.span_mem (F := fun (k : LA n K → H.W) a => k (a, part Sᶜ c.out)) ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩ m le_top
    (by rintro _ ⟨f, i, g, j, rfl⟩; exact Submodule.smul_mem _ (g (part Sᶜ c.out)) i)

omit h [NeZero n] in
theorem functions_le_tensor : (scal n X S').fns R ≤ tens ((ZetaPairing.scal n X S').fns R) ((ZetaPairing.scal 1 X S').fns R) := fun ψ m => by
  have s : IsSch .univ ψ := ⟨m.1, m.2.1, Set.subset_univ _⟩
  have c := LatticeCount₂.isSchwartz_curry₂ s
  have e : ψ = ∑ g ∈ c.finite.toFinset, fun a => g a.2 • if (fun b => ψ (a.1, b)) = g then (1 : R) else 0 := by ext a; simp
  rw [e]; refine sum_mem fun g k => ?_
  by_cases z : 0 = g; simp [← z, ← Pi.zero_def]
  have c := c.comp (fun x => if x = g then (1 : R) else 0) (if_neg z)
  refine Submodule.subset_span ⟨_, ⟨c.smooth, c.compact, fun v k x => ?_⟩, g, ?_, rfl⟩
  · have e (b) : ψ (x * v, b) = ψ (x, b) := by simpa using m.2.2 (v, 1) ⟨k, one_mem _⟩ (x, b)
    simp only [e]
  obtain ⟨a, rfl⟩ := (Set.Finite.mem_toFinset _).1 k
  exact ⟨(LatticeCount₂.isSchwartz_slice₂ s a).smooth, (LatticeCount₂.isSchwartz_slice₂ s a).compact, fun v k x => by simpa using m.2.2 (1, v) ⟨one_mem _, k⟩ (a, x)⟩

variable (hl : ∀ i, IsClassFn S' (la₁ i) ∧ IsClassFn S' (la₂ i)) (h₁ : X.IsKernel c₁) (h₂ : X.IsKernel c₂)

theorem isSupp : X.IsSupp S' (X.allow S H.𝓘) := fun I m I' s => X.isSupp_allow h.step.lev I m I' fun v k => s v (h.le k)

include hl h₁ h₂

theorem isPairing : Sys.IsPairing ((scal n X S').sys (leviFib n K) (LeviSystem H χ)) (LeviSystem H χ) (corr H χ) (pair X S' fun x y => ∑ i, la₁ i x * la₂ i y) := by
  have P (i) := ZetaPairing.isPairing H.π (Side.isStdZ h.lev h.step.nil h₁ (hl i).1) h.le (isSupp h)
  have Q (i) := ZetaPairing.isPairing (A := .univ) (X.principalSeriesAt R S fun _ : Fin 1 => χ) (Side.isStdZ h.lev h.step.nil h₂ (hl i).2) h.le fun _ _ _ _ => trivial
  have l := ker_lin h fun x y => ∑ i, la₁ i x * la₂ i y
  exact Box.isPairing P Q (End.box R H.W _ _) (End.box R R _ _) (Scal.valid _ (Cut.Twist.prod Cut.valid_fib Cut.valid_fib (.refl _)).valid (valid H χ))
    (valid H χ) (leviTotalSystem_valid₂ H χ) rfl rep_boxProduct (fun _ _ _ => rfl) (fun _ _ _ => rfl) X.valid_sys X.valid_sys functions_le_tensor (fun _ => rfl)
    (fun s k m z => Submodule.span_mono (by exact fun _ ⟨f, i, g, j, e⟩ => ⟨Submodule.subset_span ⟨f, i.1, g, j, e⟩, f, i.1, g, j, .inl i.2, e⟩) (mem_tens h m z))
    (fun _ => ⟨fun a i b j => by rw [pair, l.add a i b j, map_add], fun r a i => by rw [pair, l.smul r a i, map_smul]⟩) (pair_box h)

theorem zeta_eq {f} (hf : IsLFund X f) : leviZeta X S' (lcoef H χ) (X.allow S H.𝓘) f (prodKer c₁ c₂) (fun x y => ∑ i, la₁ i x * la₂ i y) =
    (corr H χ).cap (LeviSystem H χ) leviForget (dimX K n + dimX K 1) (push (prodKer c₁ c₂)) ∘ₗ pull S' H χ f fun x y => ∑ i, la₁ i x * la₂ i y :=
  Box.desc_eq fun s b m => (scal n X S').desc_pairing hf (framed H χ) (isPairing h hl h₁ h₂) (e := pt S') (k := leviKer X S' fun x y => ∑ i, la₁ i x * la₂ i y)
    (ℓ' := leviLat X S') (fun _ _ _ => rfl) (ker_lin h _).zero
    (fun b z j n => Prod.ext (ZetaPairing.zetaLattice_cong_eq (z := firstComponents z) X (rel_of_ne n).1.choose_spec j.1) (ZetaPairing.zetaLattice_cong_eq (z := secondComponents z) X (rel_of_ne n).2.choose_spec j.2))
    ((isCocycle H χ h₁ h₂).isCo (leviTotalSystem_valid₂ H χ) (valid H χ) (Sys.isCo_of _)) m

end ArtinAllFields.Bd.LeviKunneth
