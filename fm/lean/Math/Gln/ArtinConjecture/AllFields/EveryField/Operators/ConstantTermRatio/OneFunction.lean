import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.ChangeOfSite
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.TermRules
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open IsLocalRing
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open scoped Weak
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  (β : Pole p (F.Idx a) × Pole p (F.Idx b)) {f : GL (Fin (a + b)) K → E.𝔸 Λ}

def termAt (f : GL (Fin (a + b)) K → E.𝔸 Λ) (z : (Z2 p)ˣ × (Z2 p)ˣ) : E.𝔸 Λ :=
  mu F s S Λ (fun l₁ => mu F s S Λ (fun l₂ => cterm f (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) β.1

def Holds (κ : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ) (D : Pole p (F.Idx (a + b)) → Λ) (f : GL (Fin (a + b)) K → E.𝔸 Λ) : Prop :=
  HasAdicSumModPowers (fun α => D α • mu F s S Λ f α) (adic (E.𝕀 Λ) κ (termAt F s S Λ β f))

theorem conts (h : IsCont (E.𝕀 Λ) f) : IsCont (E.𝕀 Λ) (termAt F s S Λ β f) ∧ ∀ z : (Z2 p)ˣ × (Z2 p)ˣ,
    (IsCont (E.𝕀 Λ) fun l₁ => mu F s S Λ (fun l₂ => cterm f (cen a F z.1 * l₁, cen b F z.2 * l₂)) β.2) ∧
      ∀ l₁, IsCont (E.𝕀 Λ) fun l₂ => cterm f (cen a F z.1 * l₁, cen b F z.2 * l₂) := by
  have c := isCont_cterm F (Weak.p_mem Λ E) h
  have k := isCont_adic ((isMeas F s b S Λ).dist β.2) c
  exact ⟨(isCont_adic ((isMeas F s a S Λ).dist β.1) k :), fun z => ⟨(k.right z :), fun l => (c.right (z, l) :)⟩⟩

variable {κ : Set ((Z2 p)ˣ × (Z2 p)ˣ) → E.𝔸 Λ} {D : Pole p (F.Idx (a + b)) → Λ}

theorem holds_of_steps (d : IsDist .univ κ) (h : IsCont (E.𝕀 Λ) f) (st : ∀ e : ℕ, ∃ (ι : Type) (_ : Fintype ι) (c : ι → E.𝔸 Λ) (g : ι → GL (Fin (a + b)) K → E.𝔸 Λ),
    (∀ i, IsCont (E.𝕀 Λ) (g i)) ∧ (∀ i, Holds F s S Λ β κ D (g i)) ∧ ∀ x, f x - ∑ i, c i * g i x ∈ E.𝕀 Λ ^ e) : Holds F s S Λ β κ D f := fun e j => by
  obtain ⟨ι, _, c, g, k, w, st⟩ := st e
  have cf := conts F s S Λ β h
  have cg (i) := conts F s S Λ β (k i)
  have R := adic_steps d cf.1 (fun i => (cg i).1) (c := c) (e := e) fun z => adic_steps ((isMeas F s a S Λ).dist β.1) (cf.2 z).1 (fun i => ((cg i).2 z).1) fun l =>
    adic_steps ((isMeas F s b S Λ).dist β.2) ((cf.2 z).2 l) (fun i => ((cg i).2 z).2 l) fun l' => cterm_steps h.1 (fun i => (k i).1) st _
  have L (α) : mu F s S Λ f α - ∑ i, c i * mu F s S Λ (g i) α ∈ E.𝕀 Λ ^ e := adic_steps ((isMeas F s _ S Λ).dist α) h k st
  refine (Weak.tendsto_iff.1 (hasSum_sum (s := .univ) fun i _ => (HasAdicSumModPowers.mul_left (w i) (c i)).hasSum) e j).mono fun t m => Weak.mem_nbd_iff_exists_sub_mem_pow.1 ?_
  have := add_mem (Weak.mem_nbd_of_mem_ideal_pow (sub_mem R (sum_mem (t := t) fun α _ => Submodule.smul_of_tower_mem _ (D α) (L α)))) m
  simp only [smul_sub, Finset.smul_sum, mul_smul_comm, Finset.sum_sub_distrib] at this
  rwa [sub_sub_sub_comm, sub_add_cancel] at this

theorem holds_of_sets (d : IsDist .univ κ) {δ : Kˣ →* E.𝔸 Λ} (u : ∀ z : Kˣ, ‖z.val‖ = 1 → δ z = 1) (h : IsCont (E.𝕀 Λ) f) (r : RadInv f)
    (w : ∀ U : Set (GL (Fin (a + b)) K), IsTest .univ U → RadInv (· ∈ U) → Holds F s S Λ β κ D fun g => δ g.det * U.indicator 1 g) : Holds F s S Λ β κ D f := by
  have k : IsCont (E.𝕀 Λ) fun g : GL (Fin (a + b)) K => δ g.det⁻¹ * f g :=
    h.mul_left fun _ => (smooth_unr (δ := δ.comp invMonoidHom) fun z n => u z⁻¹ (by simp [n])).comp _
  refine holds_of_steps F s S Λ β d h fun e => ?_
  obtain ⟨ι, _, c, V, t, st⟩ := exists_steps k e
  refine ⟨ι, ‹_›, c, _, fun i => (IsCont.of_isSchwartz (isSchwartz_indicator (t i))).mul_left fun _ => (smooth_unr u).comp _, fun i => w _ (t i) fun m n g => ?_, fun g => ?_⟩
  · have : (rad m * g).det = g.det := by simpa using det_rad_levi m 1
    simp only [Set.mem_preimage, this, r m n]
  · have := Ideal.mul_mem_left _ (δ g.det) (st g)
    rw [mul_sub, ← mul_assoc, ← δ.map_mul, mul_inv_cancel, δ.map_one, one_mul, Finset.mul_sum] at this
    simpa only [mul_left_comm (δ g.det)] using this

theorem mv_eq (j) (f : GL (Fin N) K → Λ) : mv F s S j f = mu F s S Λ fun g => cycDet (E.𝔸 Λ) j g * algebraMap Λ _ (f g) :=
  congrArg (mu F s S Λ) (funext fun g => by rw [Algebra.smul_def, RingHom.map_mul]; rfl)

variable (a b) in
theorem exists_smooth (u : IsUnitDist κ) : ∃ κ', IsUnitDist κ' ∧ (∀ U, ¬ IsClopen U → κ' U = 0) ∧
    ∀ (β : Pole p (F.Idx a) × Pole p (F.Idx b)) (f : GL (Fin (a + b)) K → Λ) (I : Type) [Fintype I] (f₁ : I → GL (Fin a) K → Λ) (f₂ : I → GL (Fin b) K → Λ),
    HasCompactSupport f → (∀ i, IsSch .univ (f₁ i)) → (∀ i, IsSch .univ (f₂ i)) → (∀ l, parabolicConstantTerm f l = ∑ i, f₁ i l.1 * f₂ i l.2) →
    adic (E.𝕀 Λ) κ' (termAt F s S Λ β fun g => algebraMap Λ _ (f g)) =
      integ κ fun z => ∑ i, mv F s S 0 (fun g => f₁ i (cen a F z.1 * g)) β.1 * mv F s S a (fun g => f₂ i (cen b F z.2 * g)) β.2 := by
  have hI := Weak.p_mem Λ E
  obtain ⟨κ', u', junk, e⟩ := exists_dens hI (algebraMap _ _) u (χ := (cycDet (E.𝔸 Λ) a).comp ((cen b F).comp (MonoidHom.snd _ _)⁻¹))
    fun e => (smooth_cycDet hI a e).comp_continuous ((cont_cen F b).comp continuous_snd.inv)
  refine ⟨κ', u', junk, fun β f I _ f₁ f₂ c c₁ c₂ eq => ?_⟩
  have sm : IsSch .univ fun z : (Z2 p)ˣ × (Z2 p)ˣ => ∑ i, mv F s S 0 (fun g => f₁ i (cen a F z.1 * g)) β.1 * mv F s S a (fun g => f₂ i (cen b F z.2 * g)) β.2 :=
    .sum fun i _ => LocalMeasure.isSch_of_isLocallyConstant (((smooth_cen F (c₁ i)).comp_continuous continuous_fst).comp₂ ((smooth_cen F (c₂ i)).comp_continuous continuous_snd)
      fun x y => mv F s S 0 x β.1 * mv F s S a y β.2)
  have co {N} {g : GL (Fin N) K → Λ} (h : IsSch .univ g) (j y) : IsCont (E.𝕀 Λ) fun x => cycDet (E.𝔸 Λ) j x * algebraMap Λ _ (g (y * x)) :=
    (IsCont.of_isSchwartz ((h.precomp (Homeomorph.mulLeft y).isClosedEmbedding).comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _))).mul_left (smooth_cycDet hI j)
  have cc : Continuous fun z : (Z2 p)ˣ × (Z2 p)ˣ => cen b F z.2 := (cont_cen F b).comp continuous_snd
  have k := (IsCont.of_isSchwartz (I := E.𝕀 Λ) sm).mul_left (g := fun z => cycDet (E.𝔸 Λ) a (cen b F z.2)) fun e => by
    simpa only [comp_def] using (smooth_cycDet hI a e).comp_continuous cc
  replace e := e _ k
  simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.coe_snd, ← mul_assoc, ← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one, one_mul] at e
  rw [← adic_eq_integ (I := E.𝕀 Λ) u.dist sm, ← e]
  refine congrArg _ (funext fun z => ?_)
  · simp only [mv_eq, termAt, mu]
    rw [← adic_prod ((isMeas F s a S Λ).dist β.1) ((isMeas F s b S Λ).dist β.2) (fun i => co (c₁ i) _ _) fun i => co (c₂ i) _ _]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => (cterm_eq _).trans ?_))
    rw [← map_parabolicConstantTerm c, eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [MonoidHom.map_mul, RingHom.map_mul, cycDet_zero]; ring

variable {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
  [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ : G →ₜ* G'} (hφ : E.IsHom E' φ) (j : Λ →+* Λ') [IsLocalHom j]

theorem holds_map (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (d : IsDist .univ κ)
    (w : ∀ f : GL (Fin (a + b)) K → Λ, IsSch .univ f → RadInv f → Holds F s S Λ β κ D fun g => algebraMap Λ _ (f g))
    {f' : GL (Fin (a + b)) K → E'.𝔸 Λ'} (h : IsCont (E'.𝕀 Λ') f') (r : RadInv f') : Holds F s S' Λ' β (fun U => Edge.map hφ j (κ U)) (fun α => j (D α)) f' := by
  obtain ⟨δ, -, u, m⟩ := exists_unr F s S Λ S' hφ j hS hj
  have sm (a : Λ) (x : E.𝔸 Λ) : Edge.map hφ j (a • x) = j a • Edge.map hφ j x := by simp [CoefficientExtension₂.smul_eq]
  have le := map_le Λ hφ j
  have co := Weak.continuous_map hφ j
  generalize Edge.map hφ j = Φ at *
  refine holds_of_sets F s S' Λ' β (κ := fun U => Φ (κ U)) (d.map Φ.toAddMonoidHom) u h r fun U t i => ?_
  obtain ⟨f, c, w, e⟩ : ∃ f, IsCont (E.𝕀 Λ) f ∧ Holds F s S Λ β κ D f ∧ ∀ g, U.indicator 1 g = Φ (f g) :=
    ⟨_, .of_isSchwartz ((isSchwartz_indicator t).comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _)), w _ (isSchwartz_indicator t) fun m n g => if_congr (i m n g).to_iff rfl rfl, fun g => by by_cases k : g ∈ U <;> simp [k]⟩
  have k := conts F s S Λ β c
  have this (z) : Φ (termAt F s S Λ β f z) = termAt F s S' Λ' β (fun g => δ g.det * Φ (f g)) z := by
    refine (m (k.2 z).1 _).trans (congrArg (mu F s S' Λ' · β.1) (funext fun x => ?_))
    rw [m ((k.2 z).2 x), mu, mu, ← adic_const_mul ((isMeas F s b S' Λ').dist β.2) ((((k.2 z).2 x).map Φ le).mul_left fun _ => (smooth_unr u).comp _)]
    refine congrArg _ (funext fun y => .symm ((map_cterm c.1 Φ (fun x => ?_) δ _).trans ?_))
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← LocalMeasure.z2_smul Λ, sm, hj, LocalMeasure.z2_smul, Φ.map_one]
    · simp only [MonoidHom.map_mul, u _ (norm_cen F _), one_mul, mul_assoc]
  simpa only [Holds, e, sm, m c, map_adic d k.1 Φ le, this] using HasAdicSumModPowers.map w co

end ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
