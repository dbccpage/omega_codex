import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.GaloisNormalisedCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.CommutatorValues
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines Submodule
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R ι n : Type} [NormedCommRing R] [NormedAlgebra C R] (X : Geo S) {f : X.Λ →+* R} {χ : S.X} (W : MatRep X.K.toSubgroup ν R)

local notation "𝐫" => IsJet.r (C := C) (A := A)

def twr (f : X.Λ →+* R) (χ : S.X) : MatRep X.K.toSubgroup ν R :=
  ⟨⟨X.tw f χ, by simp only [Geo.tw, map_one, Units.val_one, one_smul]⟩, fun a b => by simp only [Geo.tw, map_mul, Units.val_mul, smul_mul_smul]⟩

theorem twistedRep_apply (g) : twr X f χ g = (χ (X.tor g) : C) • X.ρ.map f g := rfl

abbrev reducedRepTwist (χ : S.X) (η : X.K.toSubgroup →ₜ* Cˣ) : MatRep X.K.toSubgroup ν C := (twr X X.ι₀ χ).twist η

theorem twist_one_eq_twr : reducedRepTwist X χ 1 = twr X X.ι₀ χ := MonoidHom.ext fun _ => one_smul C _

theorem twistedRep_inertia_eq_scalar {g} (m : g ∈ inertiaOff X.K.toSubgroup X.T₀) : twr X f χ g = algebraMap C R (χ (X.tor g)) • 1 := by
  simp [twistedRep_apply, X.rep.unr g m]

theorem eps_τ {g} (m : g ∈ inertiaOff X.K.toSubgroup X.T₀) : eps p g = 1 :=
  let ⟨_, a, b⟩ := m; Place.eps_eq_one_of_mem_I (fun h => a (X.level₀.pPlaces_subset h)) b

theorem twistedRep_inertia_eq_one {g} (m : g ∈ inertiaOff X.K.toSubgroup X.T) : twr X f χ g = 1 := by
  simp [twistedRep_inertia_eq_scalar X (inertiaOff_anti X.sub m), X.tor_unr g m]

variable (f χ) in
theorem twistedRep_isLineMat {g} (m : g ∈ X.pivots) : IsLineMat 1 (twr X f χ g) (f ∘ X.ℓ (X.ρ g)) 0 0 := by
  have := S.charZero
  rw [twistedRep_apply, (X.pivot_triv g m).1, map_one, Units.val_one, one_smul]
  exact X.line g m R f (map_natCast (algebraMap C R) p ▸ (NeZero.ne (p : C)).isUnit.map _)

theorem twistedRep_map_reduction (g) : (twr X X.ι χ g).map 𝐫 = twr X X.ι₀ χ g := by ext; simp [twistedRep_apply, Geo.ι₀]

variable (χ) in
theorem span_range_twistedRep_eq_top : span A (.range (twr X X.ι χ)) = ⊤ := top_unique (X.spans.ge.trans (span_le.2 (Set.range_subset_iff.2 fun g =>
  (smul_mem_iff' _ (χ (X.tor g))).1 (subset_span ⟨g, rfl⟩))))

theorem reducedRepTwist_dec (η u g) : reducedRepTwist X χ η (X.dec u g) = diagonal fun j => χ (S.π u g) * η (X.dec u g) * S.ψ₀ (u, j) g := by
  ext i j; simp [twistedRep_apply, Geo.ι₀, X.ρ_dec, X.tor_dec, diagonal, mul_assoc, mul_left_comm]

theorem base_fix (c : χ ∈ S.clean) {η : X.K.toSubgroup →ₜ* Cˣ} (o : ∀ g, η g ^ p = 1) {u t}
    (e : reducedRepTwist X χ η (X.dec u (S.base u ^ p)) *ᵥ t = t) : t = 0 := funext fun j => by
  have := congrFun e j
  rw [map_pow, map_pow, reducedRepTwist_dec, diagonal_pow, mulVec_diagonal, Pi.pow_apply, mul_right_comm, mul_pow, ← Units.val_pow_eq_pow_val, o,
    Units.val_one, mul_one] at this
  exact eq_zero_of_mul_eq_self_left (fun e => S.base_ne χ c (u, j) (isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, e⟩)) this

theorem base_fix' (c : χ ∈ S.clean) {η : X.K.toSubgroup →ₜ* Cˣ} (o : ∀ g, η g ^ p = 1) (u t)
    (e : reducedRepTwist X χ η (X.dec u (S.base u)) *ᵥ t = t) : t = 0 := base_fix X c o (u := u) (by
  rw [map_pow, map_pow]; exact (MulAction.stabilizerSubmonoid (Matrix ν ν C) t).pow_mem e p)

def cpt (u : S.ι) : S.V R →ₗ[R] S.H u → ν → R := ⟨⟨fun z g j => z (u, j) g, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def Cls : Submodule R ((X.K.toSubgroup → ν → R) × S.V R) where
  carrier := {x | ∀ u, ∃ t, ∀ g, x.1 (X.dec u g) = cpt u x.2 g + (W (X.dec u g) *ᵥ t - t)}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' x y u := let ⟨s, x⟩ := x u; let ⟨t, y⟩ := y u; ⟨s + t, fun g => by simp [x, y, mulVec_add]; abel⟩
  smul_mem' c _ x u := let ⟨t, x⟩ := x u; ⟨c • t, by simp [x, mulVec_smul, smul_sub]⟩

def normalisedSemilocalCocycles : Submodule R (S.V R) where
  carrier := {z | ∀ u, cpt u z ∈ Blk.cocycles (fun g => W (X.dec u g)) ∧ cpt u z (S.base u) = 0}
  zero_mem' := by simp
  add_mem' x y u := ⟨add_mem (x u).1 (y u).1, by simp [(x u).2, (y u).2]⟩
  smul_mem' c _ x u := ⟨smul_mem _ c (x u).1, by simp [(x u).2]⟩

def sel (T : Set (Place p)) (y : S.Slot → S.V R) : Submodule R (X.K.toSubgroup → ν → R) where
  carrier := {h | (h ∈ Blk.cocycles W ∧ ∀ g ∈ inertiaOff X.K.toSubgroup T, h g = 0) ∧ ∃ z ∈ span R (.range y), (h, z) ∈ Cls X W}
  zero_mem' := ⟨by simp, 0, zero_mem _, zero_mem _⟩
  add_mem' := fun ⟨a, _, b, c⟩ ⟨a', _, b', c'⟩ => ⟨⟨add_mem a.1 a'.1, fun g m => by simp [a.2 g m, a'.2 g m]⟩, _, add_mem b b', add_mem c c'⟩
  smul_mem' := fun x _ ⟨a, _, b, c⟩ => ⟨⟨smul_mem _ x a.1, fun g m => by simp [a.2 g m]⟩, _, smul_mem _ x b, smul_mem _ x c⟩

variable {X W} {Q : n → Marked p} {x : S.Pos A}

theorem sel_iff_mem_sel_twistedRep {y h} : X.IsSelmerCocycle f χ Q y h ↔ h ∈ sel X (twr X f χ) (X.T ∪ primes X.K Q) y :=
  ⟨fun ⟨a, b, z, m, c⟩ => ⟨⟨a, b⟩, z, m, fun u => (c u).imp fun _ e g => funext (e g)⟩,
    fun ⟨⟨a, b⟩, z, m, c⟩ => ⟨a, b, z, m, fun u => (c u).imp fun _ e g => congrFun (e g)⟩⟩

theorem span_le_normalisedSemilocalCocycles {η : X.K.toSubgroup →ₜ* Cˣ} (m : ∀ l, x l ∈ coc (S.base l.1.1) fun g => (χ (S.π _ g) * η (X.dec _ g) : C) • (S.ψ l.1 g : A)) :
    span C (.range (S.vec₀ x)) ≤ normalisedSemilocalCocycles X (reducedRepTwist X χ η) := span_le.2 (Set.range_subset_iff.2 fun l u => by
  have (b : S.β) : S.vec₀ x l b ∈ coc (S.base b.1) fun g => (χ (S.π _ g) * η (X.dec _ g) : C) * S.ψ₀ b g := by
    rcases ne_or_eq b l.1 with e | rfl
    · simp [Site.vec₀, Site.vec, e]
    rw [Site.vec₀, Site.vec, Pi.single_eq_same]
    exact ⟨(S.continuous_linear (𝐫).toLinearMap).comp (m l).1, by simp [(m l).2.1], by simp [(m l).2.2, Site.ψ₀, mul_assoc]⟩
  refine ⟨⟨continuous_pi fun j => (this (u, j)).1, fun g h => funext fun j => ?_⟩, funext fun j => (this (u, j)).2.1⟩
  beta_reduce
  rw [reducedRepTwist_dec, Pi.add_apply, mulVec_diagonal]; exact (this (u, j)).2.2 g h)

theorem eq_zero_of_mem_normalisedSemilocalCocycles (c : χ ∈ S.clean) {η : X.K.toSubgroup →ₜ* Cˣ} (o : ∀ g, η g ^ p = 1) {z} (m : z ∈ normalisedSemilocalCocycles X (reducedRepTwist X χ η))
    (h : ∀ u, cpt u z ∈ Cob fun g => reducedRepTwist X χ η (X.dec u g)) : z = 0 := by
  ext ⟨u, j⟩ g
  obtain ⟨t, e⟩ := h u
  obtain rfl := base_fix' X c o u t (sub_eq_zero.1 ((e _).symm.trans (m u).2))
  exact (congrFun (e g) j).trans (by simp)

theorem sf_eq_zero_of_mem_coboundaries (l : X.AreLines Q) {h} (c : h ∈ Cob (twr X f χ)) : sf X.K.toSubgroup Q (X.rows f Q) h = 0 := by
  obtain ⟨t, e⟩ := c
  ext (i | i)
  · simp [e, twistedRep_inertia_eq_one X (τ_mem_inertiaOff (l.deep i) (l.not_mem i))]
  · simp [e, Geo.rows, dotProduct_mulVec, (twistedRep_isLineMat X f χ (l.frob i)).vecMul_φ]

variable (X χ) in
theorem continuous_twistedRep : Continuous (twr X X.ι χ) := (Units.continuous_val.comp (χ.continuous.comp X.tor.continuous)).smul X.cont

variable (C) in
def rd : (ι → ν → A) →ₗ[C] ι → ν → C := ⟨⟨fun h g => red C (h g), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

def rdV : S.V A →ₗ[C] S.V C := ⟨⟨fun h g => red C (h g), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

@[simp] theorem rdV_smul (a : A) (z : S.V A) : rdV (a • z) = 𝐫 a • rdV z := funext₂ fun _ _ => map_mul 𝐫 _ _

theorem cochainReduction_apply (h : ι → ν → A) (g) : rd C h g = red C (h g) := rfl

theorem red_mulVec (g v) : red C (twr X X.ι χ g *ᵥ v) = twr X X.ι₀ χ g *ᵥ red C v := by
  ext; simp [← twistedRep_map_reduction, mulVec, dotProduct]

theorem sf_reduction (h i) : sf X.K.toSubgroup Q (X.rows X.ι₀ Q) (rd C h) i = 𝐫 (sf X.K.toSubgroup Q (X.rows X.ι Q) h i) := by
  cases i <;> exact ((𝐫).toRingHom.map_dotProduct _ _).symm

theorem reduction_mem_coboundaries {h} (c : h ∈ Cob (twr X X.ι χ)) : rd C h ∈ Cob (twr X X.ι₀ χ) :=
  let ⟨t, e⟩ := c; ⟨red C t, fun g => by rw [cochainReduction_apply, e, map_sub, red_mulVec]⟩

theorem rdV_vec (k) : rdV (S.vec x k) = S.vec₀ x k := funext (Pi.apply_single (fun b : S.β => red C (A := A) (Γ := S.H b.1)) (fun _ => map_zero _) _ _)

variable (C) in
theorem devissage (v : ι → A) (H : ∀ μ : A →ₗ[C] C, (∀ i a, μ (a * v i) = 𝐫 a * μ (v i)) → ∀ i, μ (v i) = 0) (i) : v i = 0 := by
  have := IsNoetherianRing.of_finite C A
  obtain ⟨N, e⟩ := IsNoetherianRing.isNilpotent_nilradical A
  refine e.le ?_
  clear e
  induction N generalizing i with
  | zero => simp
  | succ N ih =>
    by_contra n
    obtain ⟨μ, ne, le⟩ := exists_le_ker_of_notMem (p := (nilradical A ^ (N + 1)).restrictScalars C) n
    refine ne (H μ (fun i a => ?_) i)
    simpa [mul_sub, sub_eq_zero, mul_comm a] using le (Ideal.mul_mem_mul (ih i) (show a - 𝐫 a • 1 ∈ nilradical A from IsJet.nil (C := C) _ (by simp)))

variable {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {M : S.Comp ρ} (gen : χ ∈ S.gen) (hx : ∀ k, x k ∈ S.Z k.1 χ) {T : Set (Place p)}
include hx

theorem vec_mem (k b) : S.vec x k b ∈ S.Z b χ := by rcases eq_or_ne b k.1 with rfl | e <;> simp [Site.vec, *]

include gen

theorem rdV_m (k) : rdV (M.m χ (S.vec x k)) = S.vec₀ x k := (funext (M.red_eq χ gen _ (vec_mem hx k))).trans (rdV_vec k)

theorem exists_cls {h} (m : h ∈ sel X (twr X X.ι χ) T (M.m χ ∘ S.vec x)) : ∃ w ∈ span A (.range (S.vec x)),
    (h, M.m χ w) ∈ Cls X (twr X X.ι χ) ∧ rdV w ∈ span C (.range (S.vec₀ x)) ∧ (rd C h, rdV w) ∈ Cls X (twr X X.ι₀ χ) := by
  obtain ⟨z, m, c⟩ := m.2
  rw [Set.range_comp, span_image] at m
  obtain ⟨w, m, rfl⟩ := m
  obtain ⟨a, e⟩ := (mem_span_range_iff_exists_fun A).1 m
  refine ⟨w, m, c, (mem_span_range_iff_exists_fun C).2 ⟨fun k => 𝐫 (a k), by simp [← e, rdV_vec]⟩, fun u => ?_⟩
  obtain ⟨t, c⟩ := c u
  refine ⟨red C t, fun g => (congrArg (red C) (c g)).trans ?_⟩
  rw [map_add, map_sub, red_mulVec, show rdV w = rdV (M.m χ w) by simp [← e, rdV_vec, rdV_m gen hx]]; rfl

theorem reduction_mem_sel {h} (m : h ∈ sel X (twr X X.ι χ) T (M.m χ ∘ S.vec x)) : rd C h ∈ sel X (twr X X.ι₀ χ) T (S.vec₀ x) :=
  let ⟨_, _, _, c⟩ := exists_cls gen hx m
  ⟨⟨⟨continuous_pi fun j => (S.continuous_linear (𝐫).toLinearMap).comp (continuous_pi_iff.1 m.1.1.1 j),
    fun a b => by simp only [cochainReduction_apply, m.1.1.2, map_add, red_mulVec]⟩, fun g i => by rw [cochainReduction_apply, m.1.2 g i, map_zero]⟩, _, c⟩

theorem cob_of_acyclic [DecidableEq n] (ind : LinearIndependent C (S.vec₀ x)) (l : X.AreLines Q) {J} (ac : X.Acyclic χ Q (S.vec₀ x) J) {h}
    (m : h ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K Q) (M.m χ ∘ S.vec x)) (z : ∀ i, sf X.K.toSubgroup Q (X.rows X.ι Q) h (Charts.sel J i) = 0) :
    h ∈ Cob (twr X X.ι χ) := by
  have ne : (χ (X.tor X.τ) : C) - 1 ≠ 0 := fun e => X.clean_τ χ gen.1 (by simp [Units.val_eq_one.1 (sub_eq_zero.1 e)])
  wlog o : h X.τ = 0 generalizing h
  · obtain ⟨t, e⟩ : ∃ t, ((χ (X.tor X.τ) : C) - 1) • t = h X.τ := ⟨_, smul_inv_smul₀ ne _⟩
    have b : (fun g => twr X X.ι χ g *ᵥ t - t) ∈ Cob (twr X X.ι χ) := ⟨t, fun _ => rfl⟩
    exact (sub_mem_iff_left _ b).1 (this (sub_mem m ⟨⟨⟨((continuous_twistedRep X χ).matrix_mulVec continuous_const).sub continuous_const, cob_le b⟩,
      fun g m => by simp [twistedRep_inertia_eq_one X (inertiaOff_anti Set.subset_union_left m)]⟩, 0, zero_mem _, fun u => ⟨t, by simp⟩⟩)
      (by simpa [sf_eq_zero_of_mem_coboundaries l b]) (by simp [← e, twistedRep_inertia_eq_scalar X X.τ_mem, smul_mulVec, sub_smul]))
  obtain ⟨⟨co, unr⟩, _, m, e⟩ := m
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun A).1 m
  choose t e using fun u => e u
  suffices h = 0 from this ▸ zero_mem _
  ext g j
  refine devissage C (Sum.elim (uncurry h) (Sum.elim (uncurry t) c)) (fun μ sm => ?_) (.inl (g, j))
  simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, uncurry] at sm ⊢
  have m : ∑ k, μ (c k) • S.vec₀ x k ∈ span C (.range (S.vec₀ x)) := (mem_span_range_iff_exists_fun C).2 ⟨_, rfl⟩
  have e (u g) : μ ∘ h (X.dec u g) = cpt u (∑ k, μ (c k) • S.vec₀ x k) g + (twr X X.ι₀ χ (X.dec u g) *ᵥ μ ∘ t u - μ ∘ t u) := by
    rw [show h _ = _ from e u g]
    ext j; simp [← rdV_m (M := M) gen hx, cpt, rdV, mul_comm (c _), sm, ← twistedRep_map_reduction, mulVec, dotProduct, mul_comm (μ (c _))]
  obtain ⟨s, hs⟩ := ac (fun g => μ ∘ h g) (sel_iff_mem_sel_twistedRep.2 ⟨⟨⟨continuous_pi fun j => (S.continuous_linear μ).comp (continuous_pi_iff.1 co.1 j),
    fun a b => by ext; simp [co.2, sm, ← twistedRep_map_reduction, mulVec, dotProduct]⟩, fun g m => by ext; simp [unr g m]⟩, _, m, fun u => ⟨_, e u⟩⟩) fun i => by
      rw [← μ.map_zero, ← z i]; cases Charts.sel J i <;> simp [dotProduct, sm, Geo.rows, Geo.ι₀]
  have hs (g) : μ ∘ h g = twr X X.ι₀ χ g *ᵥ s - s := hs g
  obtain rfl : s = 0 := (smul_eq_zero_iff_right ne).1 (by simpa [o, twistedRep_inertia_eq_scalar X X.τ_mem, smul_mulVec, sub_smul] using (hs X.τ).symm)
  simp only [mulVec_zero, sub_zero] at hs
  have lz := span_le_normalisedSemilocalCocycles (X := X) (χ := χ) (η := 1) (fun l => by simpa [Site.Z] using hx l) m
  have t0 (u) : μ ∘ t u = 0 := base_fix' X gen.1 (η := 1) (by simp) u _ (by
    have := (e u (S.base u)).symm
    rwa [(lz u).2, hs, zero_add, sub_eq_zero, ← twist_one_eq_twr] at this)
  simp only [hs, t0, mulVec_zero, sub_zero, add_zero] at e
  exact ⟨fun g => congrFun (hs g), fun u => congrFun (t0 u), Fintype.linearIndependent_iff.1 ind _ (funext₂ fun b g => congrFun (e b.1 g).symm b.2)⟩

end ArtinSoluble.L.Crys.CrystallineAscent
