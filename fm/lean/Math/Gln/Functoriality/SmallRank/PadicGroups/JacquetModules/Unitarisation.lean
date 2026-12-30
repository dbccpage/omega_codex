import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
section
variable {G : Type} [Group G] (H : Subgroup G)
def CosetFinsum (φ : G → ℂ) : ℂ := ∑ᶠ q : G ⧸ H, φ q.out
def HasFiniteCosetSupport₃ (φ : G → ℂ) : Prop := (Function.support fun q : G ⧸ H => φ q.out).Finite
def IsRightInvariantUnder₃ (φ : G → ℂ) : Prop := ∀ g, ∀ h ∈ H, φ (g * h) = φ g
variable {H} {φ ψ : G → ℂ}
theorem IsRightInvariantUnder₃.out (r : IsRightInvariantUnder₃ H φ) (g : G) : φ (QuotientGroup.mk g : G ⧸ H).out = φ g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g; rw [e, r g h h.2]
theorem IsRightInvariantUnder₃.shift (r : IsRightInvariantUnder₃ H φ) (a : G) : CosetFinsum H (fun g => φ (a * g)) = CosetFinsum H φ := by
  rw [CosetFinsum, CosetFinsum, ← finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (G ⧸ H)) (f := fun q => φ q.out)]
  refine finsum_congr fun q => ?_
  rw [← r.out, MulAction.toPerm_apply]; congr 2
  exact MulAction.Quotient.mk_smul_out H a q
theorem HasFiniteCosetSupport₃.mul (f : HasFiniteCosetSupport₃ H φ) (ψ : G → ℂ) : HasFiniteCosetSupport₃ H fun g => φ g * ψ g := f.subset fun q h => left_ne_zero_of_mul h
theorem HasFiniteCosetSupport₃.mul' (f : HasFiniteCosetSupport₃ H φ) (ψ : G → ℂ) : HasFiniteCosetSupport₃ H fun g => ψ g * φ g := f.subset fun q h => right_ne_zero_of_mul h
theorem cosetSum_add₂ (f : HasFiniteCosetSupport₃ H φ) (f' : HasFiniteCosetSupport₃ H ψ) : CosetFinsum H (fun g => φ g + ψ g) = CosetFinsum H φ + CosetFinsum H ψ := finsum_add_distrib f f'
theorem cosetSum_const_mul (c : ℂ) : CosetFinsum H (fun g => c * φ g) = c * CosetFinsum H φ := (mul_finsum _ c).symm
theorem SS_map_conj (f : HasFiniteCosetSupport₃ H φ) : CosetFinsum H (fun g => starRingEnd ℂ (φ g)) = starRingEnd ℂ (CosetFinsum H φ) :=
  ((starRingEnd ℂ).toAddMonoidHom.map_finsum f).symm
theorem cosetSum_re_pos (f : HasFiniteCosetSupport₃ H φ) (r : IsRightInvariantUnder₃ H φ) (h : ∀ g, 0 ≤ (φ g).re) {g} (h0 : 0 < (φ g).re) : 0 < (CosetFinsum H φ).re := by
  have := Complex.reAddGroupHom.map_finsum f
  rw [CosetFinsum, show (∑ᶠ q : G ⧸ H, φ q.out).re = _ from this]
  exact finsum_pos (fun q => h _) ⟨QuotientGroup.mk g, by rwa [r.out]⟩
    (f.subset fun q h e => h (by simp [show φ q.out = 0 from e]))
theorem HasFiniteCosetSupport₃.of [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (H : Set G)) {C : Set G} (hC : IsCompact C)
    (h : ∀ g, φ g ≠ 0 → ∃ h ∈ H, g * h ∈ C) : HasFiniteCosetSupport₃ H φ := by
  obtain ⟨T, -, hT⟩ := cover_cosets ho hC
  refine (T.finite_toSet.image QuotientGroup.mk).subset fun q hq => ?_
  obtain ⟨a, ha, hc⟩ := h _ hq
  obtain ⟨t, ht, e⟩ := hT _ hc
  refine ⟨t, ht, (QuotientGroup.eq.2 ?_).trans q.out_eq⟩
  simpa [mul_assoc] using H.mul_mem e (H.inv_mem ha)
variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
theorem exists_fac (f : V →ₗ[ℂ] W) (g : V →ₗ[ℂ] X) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ s : W →ₗ[ℂ] X, ∀ x, s (f x) = g x := by
  obtain ⟨r, e⟩ := ((LinearMap.ker f).liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  exact ⟨(LinearMap.ker f).liftQ g h ∘ₗ r, fun x =>
    congrArg ((LinearMap.ker f).liftQ g h) (LinearMap.congr_fun e (Submodule.Quotient.mk x))⟩
variable {π : Representation ℂ G V} {τ : Representation ℂ G W} {ρ : Representation ℂ G X}
theorem SubQ.trans (a : SubQ π τ) (b : SubQ τ ρ) : SubQ π ρ := by
  obtain ⟨A, T, hA, hT, e⟩ := a; obtain ⟨B, S, hB, hS, e'⟩ := b
  refine ⟨A ⊓ B.comap T, S ∘ₗ T, fun g x hx => ⟨hA g x hx.1, ?_⟩, eq_top_iff.2 fun z _ => ?_, fun g x hx => ?_⟩
  · show T _ ∈ B
    rw [e g x hx.1]; exact hB g _ hx.2
  · obtain ⟨y, hy, rfl⟩ : z ∈ B.map S := by simp [hS]
    obtain ⟨x, hx, rfl⟩ : y ∈ A.map T := by simp [hT]
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · simp [e g x hx.1, e' g _ hx.2]
theorem subquotient_subrepresentation {A} (hA : Inv π A) : SubQ π (sub π A hA) := by
  obtain ⟨r, e⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  have h : ∀ x (hx : x ∈ A), r x = ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun e ⟨x, hx⟩
  exact ⟨A, r, hA, eq_top_iff.2 fun x _ => ⟨x, x.2, h _ _⟩, fun g x hx => by rw [h _ hx, h _ (hA g x hx)]; rfl⟩
theorem subquotient_quotient {A} (hA : Inv π A) : SubQ π (quo π A hA) := ⟨⊤, _, inv_top, by simp, eqOn_mkQ hA⟩
theorem EqOn.subquotient_of_injective {T : V →ₗ[ℂ] W} (e : EqOn π τ ⊤ T) (hi : Function.Injective T) : SubQ τ π := by
  obtain ⟨r, h⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have h : ∀ x, r (T x) = x := LinearMap.congr_fun h
  refine ⟨_, r, e.map inv_top le_rfl, eq_top_iff.2 fun x _ => ⟨_, ⟨x, trivial, rfl⟩, h x⟩, ?_⟩
  rintro g _ ⟨x, -, rfl⟩; rw [← e g x trivial, h, h]
def IsInvariantInnerProduct (π : Representation ℂ G V) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop := (∀ x, x ≠ 0 → 0 < (ip x x).re) ∧
  (∀ x y, ip y x = starRingEnd ℂ (ip x y)) ∧ ∀ g x y, ip (π g x) (π g y) = ip x y
theorem IsInvariantInnerProduct.orth {ip} (h : IsInvariantInnerProduct π ip) {J : Subgroup G} {x y} (hx : x ∈ fx π J) (hy : y ∈ cv π J) : ip x y = 0 :=
  coinvariantsKer_le₂ (S := LinearMap.ker (ip x)) (fun a ha ξ => by
    rw [LinearMap.mem_ker, map_sub, ← h.2.2 a x ξ, hx a ha, sub_self]) hy
theorem cv_tw_eq_of_trivial {χ : G →* ℂˣ} {U : Subgroup G} (h : ∀ u ∈ U, χ u = 1) : cv (tw π χ) U = cv π U :=
  coinvariantsKer_congr fun a ha => by ext; simp [h a ha]
theorem inv_tw {χ : G →* ℂˣ} {A} : Inv (tw π χ) A ↔ Inv π A :=
  ⟨fun h g x hx => by simpa [smul_smul] using A.smul_mem ((χ g)⁻¹ : ℂ) (h g x hx),
   fun h g x hx => A.smul_mem _ (h g x hx)⟩
theorem irr_tw {χ : G →* ℂˣ} (h : Irred π) : Irred (tw π χ) := ⟨h.1, fun A hA => h.2 A (inv_tw.1 hA)⟩
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W}
namespace JD
theorem smooth_tw {χ : G →* ℂˣ} (h : ∀ g ∈ D.G0, χ g = 1) (hs : Smooth π) : Smooth (tw π χ) := smooth_iff.2 fun x => by
  filter_upwards [smooth_iff.1 hs x, D.K_open.mem_nhds D.K.one_mem] with g a b
  simp [a, h g (D.K_le_G0 b)]
theorem cpt_tw {χ : G →* ℂˣ} (h : ∀ g ∈ D.G0, χ g = 1) (hc : D.Cpt π) : D.Cpt (tw π χ) := fun m x =>
  let ⟨C, a, b⟩ := hc m x
  ⟨C, a, fun g hg => b g fun e => hg (by
    rw [cv_tw_eq_of_trivial fun u hu => h u (D.K_le_G0 (D.J_le m hu))]; exact Submodule.smul_mem _ _ e)⟩
theorem exists_invariantInner_of_cuspidal (hs : Smooth π) (hi : Irred π) (hc : D.Cpt π) (hu : D.HasUnitaryCentralScalars π) : ∃ ip, IsInvariantInnerProduct π ip := by
  have := hi.1
  obtain ⟨x0, hx0⟩ := exists_ne (0 : V)
  obtain ⟨m, hm, hx⟩ := D.exists_mem_fixedVectors_congruence hs x0
  obtain ⟨l0, hl0⟩ := Module.Projective.exists_dual_eq_one ℂ hx0
  let l := l0 ∘ₗ ej hs (D.J_cpt m)
  let H : Subgroup G :=
    { carrier := {g | ∃ μ ∈ D.Λ, D.Cen μ ∧ g * (D.t μ)⁻¹ ∈ D.J m}
      one_mem' := ⟨0, zero_mem _, fun _ _ _ => rfl, by simp [t_zero]⟩
      mul_mem' := fun {a b} ⟨μ, h1, h2, h3⟩ ⟨ν, h4, h5, h6⟩ => ⟨μ + ν, add_mem h1 h4, fun x y r => by
        simp [h2 x y r, h5 x y r], by
        convert mul_mem h3 h6 using 1
        rw [D.t_add h1 h4, ← D.t_neg h1, mul_assoc a (D.t (-μ)), D.t_cen (neg_mem h1) (fun x y r => by simp [h2 x y r]),
          D.t_neg h1]; group⟩
      inv_mem' := fun {a} ⟨μ, h1, h2, h3⟩ => ⟨-μ, neg_mem h1, fun x y r => by simp [h2 x y r], by
        convert inv_mem h3 using 1
        rw [D.t_neg h1, inv_inv, ← D.t_cen h1 h2]; group⟩ }
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := D.J m)
    (fun j hj => ⟨0, zero_mem _, fun _ _ _ => rfl, by simpa [t_zero] using hj⟩) (D.J_open m)
  let f : V → G → ℂ := fun x g => l (π g⁻¹ x)
  have hf : ∀ x, HasFiniteCosetSupport₃ H (f x) := fun x => by
    obtain ⟨C, a, b⟩ := hc m x
    refine HasFiniteCosetSupport₃.of ho a.inv fun g hg => ?_
    obtain ⟨μ, h1, h2, h3⟩ := b g⁻¹ fun e => hg (by simp [f, l, ej_eq_zero_of_mem_cv _ _ e])
    exact ⟨D.t μ, ⟨μ, h1, h2, by simp⟩, by simpa [← D.t_cen h1 h2] using h3⟩
  have hr : ∀ x y, IsRightInvariantUnder₃ H fun g => starRingEnd ℂ (f x g) * f y g := fun x y g h hh => by
    obtain ⟨μ, h1, h2, h3⟩ := H.inv_mem hh
    obtain ⟨c, c1, e⟩ := hu μ h1 h2
    have : ∀ x, f x (g * h) = c * f x g := fun x => by
      simp only [f, l, _root_.mul_inv_rev, LinearMap.comp_apply]
      rw [← inv_mul_cancel_right h⁻¹ (D.t μ), pi_mul, pi_mul, ej_apply_translate _ _ h3, e]; simp
    simp only [this, map_mul]
    rw [mul_mul_mul_comm, Complex.conj_mul', c1]; simp
  have hf' : ∀ x y, HasFiniteCosetSupport₃ H fun g => starRingEnd ℂ (f x g) * f y g := fun x y => (hf y).mul' _
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun x y => CosetFinsum H fun g => starRingEnd ℂ (f x g) * f y g)
    (fun x x' y => by simp only [f, map_add, add_mul]; exact cosetSum_add₂ (hf' x y) (hf' x' y))
    (fun c x y => by simp only [f, map_smul, smul_eq_mul, map_mul, mul_assoc]; exact cosetSum_const_mul _)
    (fun x y y' => by simp only [f, map_add, mul_add]; exact cosetSum_add₂ (hf' x y) (hf' x y'))
    (fun c x y => by simp only [f, map_smul, smul_eq_mul, mul_left_comm _ c]; exact cosetSum_const_mul _),
    fun x hx' => ?_, fun x y => ?_, fun g x y => ?_⟩
  · have : ∃ g, f x g ≠ 0 := by
      by_contra h; push Not at h
      have : l x0 = 0 := gen_le' (π := π) (S := {x}) (A := LinearMap.ker l)
        (by rintro g _ rfl; simpa [f] using h g⁻¹) (show x0 ∈ _ by simp [irr_gen hi hx'])
      simp [l, ej_eq_self_of_mem_fx _ _ hx, hl0] at this
    obtain ⟨g, hg⟩ := this
    refine cosetSum_re_pos (hf' x x) (hr x x) (fun g => ?_) (g := g) ?_ <;> simp only [Complex.conj_mul'] <;> norm_cast <;> positivity
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← SS_map_conj (hf' x y)]; simp only [map_mul, Complex.conj_conj, mul_comm]
  · simp only [LinearMap.mk₂'ₛₗ_apply]
    rw [← (hr x y).shift g⁻¹]; simp [f, pi_mul]
theorem coef_cpt (hs : Smooth π) (hc : D.Cpt π) {ip} {χ : G →* ℂˣ} (h : ∀ g ∈ D.G0, χ g = 1)
    (hi : IsInvariantInnerProduct (tw π χ) ip) (x y : V) : ∃ C, IsCompact C ∧ ∀ g ∈ D.G0, ip x (π g y) ≠ 0 → g ∈ C := by
  obtain ⟨m, -, hx⟩ := D.exists_mem_fixedVectors_congruence (D.smooth_tw h hs) x
  obtain ⟨C, a, b⟩ := hc m y
  obtain ⟨C', a', b'⟩ := D.fibre a 0
  exact ⟨C', a', fun g hg e => b' g hg (b g fun e' => e (hi.orth hx (by
    rwa [cv_tw_eq_of_trivial fun u hu => h u (D.K_le_G0 (D.J_le m hu))])))⟩
theorem level_cusp (hs : Smooth π) (hg : gen π (fx π (D.J m)) = ⊤) (s : SubQ π τ) (hi : Irred τ) (hc : D.Cusp τ) :
    fx τ (D.J m) ≠ ⊥ := fun h0 => by
  classical
  obtain ⟨A, T, hA, hT, e⟩ := s
  have hs' := e.smooth hT hs
  have := hi.1
  obtain ⟨χ, h1, h2⟩ := D.exists_tw (D.cen_scalar hs' hi)
  have hc' := D.cusp_cpt hs' hc
  obtain ⟨ip, hp⟩ := D.exists_invariantInner_of_cuspidal (D.smooth_tw h1 hs') (irr_tw hi) (D.cpt_tw h1 hc') h2
  have inv : ∀ g ∈ D.G0, ∀ x y, ip (τ g x) (τ g y) = ip x y := fun g hg x y => by simpa [h1 g hg] using hp.2.2 g x y
  obtain ⟨y0, hy0⟩ := exists_ne (0 : W)
  obtain ⟨x0, hx0, rfl⟩ : y0 ∈ A.map T := by simp [hT]
  obtain ⟨m', -, hy⟩ := D.exists_mem_fixedVectors_congruence hs' (T x0)
  let M := ip (T x0) ∘ₗ T ∘ₗ ej hs (D.J_cpt m')
  have hM : ∀ x ∈ A, M x = ip (T x0) (T x) := fun x hx => by
    have h3 := (e.sub hA).ej (smooth_sub hs hA) (D.J_cpt m') hs' ⟨x, hx⟩
    have h4 := (eqOn_val hA).ej (smooth_sub hs hA) (D.J_cpt m') hs ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h3 h4
    simp only [M, LinearMap.comp_apply]
    rw [← h4, h3, ← sub_eq_zero, ← map_sub]
    refine hp.orth (J := D.J m') (fun j hj => by simpa [h1 j (D.K_le_G0 (D.J_le _ hj))] using hy j hj) ?_
    rw [cv_tw_eq_of_trivial fun u hu => h1 u (D.K_le_G0 (D.J_le _ hu))]; exact ej_sub_mem_cv _ _ _
  let a : W → G → ℂ := fun y g => if g ∈ D.G0 then ip y (τ g (T x0)) else 0
  have ha : ∀ y, HasFiniteCosetSupport₃ (D.J m') (a y) := fun y =>
    let ⟨C, c1, c2⟩ := D.coef_cpt hs' hc' h1 hp y (T x0)
    HasFiniteCosetSupport₃.of (D.J_open m') c1 fun g hg => ⟨1, one_mem _, by
      simp only [a, ne_eq, ite_eq_right_iff, not_forall] at hg; rw [mul_one]; exact c2 g hg.1 hg.2⟩
  have hr : ∀ x y, IsRightInvariantUnder₃ (D.J m') fun g => a y g * M (π g⁻¹ x) := fun x y g j hj => by
    simp only [a, M, _root_.mul_inv_rev, pi_mul, hy j hj, LinearMap.comp_apply, ej_apply_translate _ _ (inv_mem hj),
      D.G0.mul_mem_cancel_right (D.K_le_G0 (D.J_le _ hj))]
  have pos : 0 < (CosetFinsum (D.J m') fun g => a (T x0) g * M (π g⁻¹ x0)).re := by
    have : ∀ g, a (T x0) g * M (π g⁻¹ x0) = (‖a (T x0) g‖ ^ 2 : ℝ) := fun g => by
      simp only [a]; split_ifs with hg
      · rw [hM _ (hA _ _ hx0), e _ _ hx0, ← inv g hg _ (τ g⁻¹ _), pi_inv', hp.2.1 (T x0) (τ g _), Complex.mul_conj']; simp
      · simp
    refine cosetSum_re_pos ((ha _).mul _) (hr _ _) (fun g => by rw [this, Complex.ofReal_re]; positivity) (g := 1) ?_
    rw [this]; simpa [a, ← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 fun e => (hp.1 _ hy0).ne' (congrArg Complex.re e)) 2
  let Z : Submodule ℂ V :=
    { carrier := {x | CosetFinsum (D.J m') (fun g => a (T x0) g * M (π g⁻¹ x)) = 0}
      zero_mem' := by simp [CosetFinsum]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add, mul_add] at hx hy ⊢
        rw [cosetSum_add₂ ((ha _).mul _) ((ha _).mul _), hx, hy, add_zero]
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, map_smul, smul_eq_mul, mul_left_comm _ c] at hx ⊢
        rw [cosetSum_const_mul, hx, mul_zero] }
  refine pos.ne' (congrArg Complex.re (show x0 ∈ Z from
    gen_le' (π := π) (S := fx π (D.J m)) (A := Z) (fun h w hw => ?_) (hg ▸ Submodule.mem_top)))
  let Z' : Submodule ℂ W :=
    { carrier := {y | CosetFinsum (D.J m') (fun g => a (τ h y) g * M (π g⁻¹ (π h w))) = 0}
      zero_mem' := by simp [CosetFinsum, a]
      add_mem' := fun {x y} hx hy => by
        have : ∀ g, a (τ h (x + y)) g = a (τ h x) g + a (τ h y) g := fun g => by simp only [a]; split_ifs <;> simp
        simp only [Set.mem_setOf_eq, this, add_mul] at hx hy ⊢
        rw [cosetSum_add₂ ((ha _).mul _) ((ha _).mul _), hx, hy, add_zero]
      smul_mem' := fun c x hx => by
        have : ∀ g, a (τ h (c • x)) g = starRingEnd ℂ c * a (τ h x) g := fun g => by simp only [a]; split_ifs <;> simp
        simp only [Set.mem_setOf_eq, this, mul_assoc] at hx ⊢
        rw [cosetSum_const_mul, hx, mul_zero] }
  have : cv τ (D.J m) ≤ Z' := coinvariantsKer_le₂ fun j hj y => by
    have g0 : h * j * h⁻¹ ∈ D.G0 := by rw [mem_G0, hc_mul, hc_mul, hc_inv, D.hc_K (D.J_le _ hj)]; simp
    have h5 : ∀ g, a (τ h (τ j y - y)) g = a (τ h (τ j y)) g + -1 * a (τ h y) g := fun g => by
      simp only [a]; split_ifs <;> simp [sub_eq_add_neg]
    show CosetFinsum _ _ = 0
    simp only [h5, add_mul, mul_assoc]
    rw [cosetSum_add₂ ((ha _).mul _) (((ha _).mul _).mul' _), cosetSum_const_mul, ← (hr (π h w) (τ h (τ j y))).shift (h * j * h⁻¹),
      neg_one_mul, add_neg_eq_zero]
    congr 1; funext g
    congr 1
    · simp only [a, D.G0.mul_mem_cancel_left g0]; split_ifs
      · rw [← inv _ g0 (τ h y), ← pi_mul, ← pi_mul, ← pi_mul, inv_mul_cancel_right]
      · rfl
    · simp [pi_mul, pi_inv, hw _ (inv_mem hj)]
  have h6 := this ((ej_eq_zero_iff_mem_cv hs' (D.J_cpt m)).1 (h0.le (ej_mem_fx _ _ (τ h⁻¹ (T x0)))))
  have h7 : CosetFinsum _ _ = 0 := h6
  rwa [pi_inv'] at h7
theorem subquotient_jacquetModule (hs : Smooth π) (h : μ ∈ D.Λ) (s : SubQ π τ) : SubQ (D.jac π μ) (D.jac τ μ) := by
  obtain ⟨A, T, hA, hT, e⟩ := s
  obtain ⟨S, hS⟩ := exists_fac ((cv π (D.U μ)).mkQ ∘ₗ A.subtype) ((cv τ (D.U μ)).mkQ ∘ₗ T ∘ₗ A.subtype) fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2 ((e.sub hA).cv _ ((D.exh h).inter hs hA ((Submodule.Quotient.mk_eq_zero _).1 hx)))
  refine ⟨A.map (cv π (D.U μ)).mkQ, S, ?_, eq_top_iff.2 fun y _ => ?_, ?_⟩
  · rintro l _ ⟨x, hx, rfl⟩; exact ⟨_, hA l x hx, rfl⟩
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, hx, rfl⟩ : y ∈ A.map T := by simp [hT]
    exact ⟨_, ⟨x, hx, rfl⟩, hS ⟨x, hx⟩⟩
  · rintro l _ ⟨x, hx, rfl⟩
    exact (hS ⟨_, hA l x hx⟩).trans ((congrArg (cv τ (D.U μ)).mkQ (e l x hx)).trans
      (congrArg (D.jac τ μ l) (hS ⟨x, hx⟩)).symm)
theorem level (hs : Smooth π) (hm : 0 < m) (hg : gen π (fx π (D.J m)) = ⊤) (s : SubQ π τ) (hi : Irred τ) :
    fx τ (D.J m) ≠ ⊥ := by
  have hs' : Smooth τ := let ⟨_, _, _, a, b⟩ := s; b.smooth a hs
  obtain ⟨μ, h, B, hB, a, b, c, -⟩ := D.exists_supp hs' hi
  have g2 : gen (D.jac π μ) (fx (D.jac π μ) ((D.levi μ h).J m)) = ⊤ := top_le_iff.1
    (D.jac_gen h (fun k hk x => D.compact_apply_mem_fixed hk) hg ▸ gen_le (gen_inv _) fun y hy => mem_gen' (D.fixedVectors_map_le_jacquet h hy))
  have := (D.levi μ h).level_cusp (D.jac_smooth hs) g2 ((D.subquotient_jacquetModule hs h s).trans (subquotient_quotient hB)) b c
  refine D.fixedVectors_ne_bot_of_jacquet hs' hm h fun e => this (eq_bot_iff.2 fun y hy => ?_)
  obtain ⟨x, -, h1, rfl⟩ := (eqOn_mkQ hB).fx (D.jac_smooth hs') ((D.levi μ h).J_cpt m) inv_top a hy (by simp)
  rw [show x = 0 from e.le h1]; simp
theorem level_sub (hs : Smooth π) (hm : 0 < m) (hg : gen π (fx π (D.J m)) = ⊤) {A} (hA : Inv π A) (h0 : A ≠ ⊥) :
    A ⊓ fx π (D.J m) ≠ ⊥ := fun e => by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff A).1 h0
  have hB := gen_inv (π := π) {x}
  have : Nontrivial (gen π {x}) := ⟨⟨⟨x, mem_gen' rfl⟩, 0, fun e => hx0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨C, hC, hi⟩ := exists_max (π := sub π _ hB) ⟨{⟨x, mem_gen' rfl⟩}, Submodule.map_injective_of_injective
    (gen π {x}).subtype_injective (by rw [(eqOn_val hB).gen]; simp)⟩
  refine D.level hs hm hg ((subquotient_subrepresentation hB).trans (subquotient_quotient hC)) hi (eq_bot_iff.2 fun y hy => ?_)
  obtain ⟨z, -, h1, rfl⟩ := (eqOn_mkQ hC).fx (smooth_sub hs hB) (D.J_cpt m) inv_top
    (smooth_quo (smooth_sub hs hB) hC) hy (by simp)
  have : z.1 = 0 := e.le ⟨gen_le hA (by simpa) z.2, fun j hj => congrArg Subtype.val (h1 j hj)⟩
  rw [show z = 0 from Subtype.ext this]; simp
theorem fg_level (hs : Smooth π) (hf : IsFinitelyGeneratedRep π) : ∃ m, 0 < m ∧ gen π (fx π (D.J m)) = ⊤ := by
  obtain ⟨S, hS⟩ := hf
  choose m hm using D.exists_mem_fixedVectors_congruence hs
  exact ⟨S.sup m + 1, Nat.succ_pos _, top_le_iff.1 (hS ▸ gen_le (gen_inv _) fun x hx =>
    mem_gen' (D.fixedVectors_congruence_mono ((Finset.le_sup hx).trans (Nat.le_succ _)) (hm x).2))⟩
include D in
theorem exists_irr_sub (ha : Admis π) (hf : IsFinitelyGeneratedRep π) [Nontrivial V] : ∃ A : Submodule ℂ V, Inv π A ∧ A ≠ ⊥ ∧
    ∀ B ≤ A, Inv π B → B = ⊥ ∨ B = A := by
  classical
  obtain ⟨m, hm, hg⟩ := D.fg_level ha.1 hf
  have := fd_adm ha (D.J_open m)
  have ne : ∃ n, ∃ A, Inv π A ∧ A ≠ ⊥ ∧ Module.finrank ℂ (A ⊓ fx π (D.J m) : Submodule ℂ V) = n :=
    ⟨_, ⊤, inv_top, top_ne_bot, rfl⟩
  obtain ⟨A, hA, h0, e⟩ := Nat.find_spec ne
  have le := gen_le hA (S := (A ⊓ fx π (D.J m) : Submodule ℂ V)) fun _ h => h.1
  refine ⟨_, gen_inv (A ⊓ fx π (D.J m) : Submodule ℂ V), fun h => D.level_sub ha.1 hm hg hA h0
    (eq_bot_iff.2 fun x hx => h.le (mem_gen' hx)), fun B hB hB' => or_iff_not_imp_left.2 fun b0 => ?_⟩
  have : FiniteDimensional ℂ (A ⊓ fx π (D.J m) : Submodule ℂ V) := Submodule.finiteDimensional_of_le inf_le_right
  have := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (fx π (D.J m)) (hB.trans le))
    (e ▸ Nat.find_min' ne ⟨B, hB', b0, rfl⟩)
  exact le_antisymm hB (gen_le hB' fun x hx => (this.ge hx).1)
end JD
end LocalHarmonicAnalysis.Jac
