import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Interpolation.HolomorphicVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Interpolation.DenseTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.ArtinianPolynomials
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
open Loc Blk Chars
open IteratedIntegrals (uniformiserPowers)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K}
  {A B : Type} [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A]
  [NormedCommRing B] [NormedAlgebra (PadicAlgCl p) B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
  [NormedAlgebra ℂ_[p] B] [IsScalarTower (PadicAlgCl p) ℂ_[p] B]
  [HasQuad K] {Λ : Legs F} {N a : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [IsUltrametricDist V] [CompleteSpace V]
  [FiniteDimensional ℂ_[p] A] [IsLocalRing A] (D : Dat Λ N a V) (β : Fin N → Kˣ →ₜ* Aˣ)

variable (p A) in
theorem exists_res : ∃ x : A →ₐ[ℂ_[p]] ℂ_[p], (∀ a, IsUnit a ↔ x a ≠ 0) ∧ IsNilpotent (RingHom.ker x) := (Red.exists_res ℂ_[p] A).imp fun x h => ⟨h, by
  have := IsArtinianRing.of_finite ℂ_[p] A
  rw [show RingHom.ker x = IsLocalRing.maximalIdeal A by ext; simp [h], ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot⟩

theorem prod_val {ι : Type} (s : Finset ι) (δ : ι → Kˣ →ₜ* Bˣ) (e : ι → ℕ) (u) : ((∏ i ∈ s, δ i ^ e i) u : B) = ∏ i ∈ s, (δ i u : B) ^ e i :=
  let f : (Kˣ →ₜ* Bˣ) →* B := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
  (map_prod f _ _).trans (Finset.prod_congr rfl fun _ _ => map_pow f _ _)

theorem exists_form {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] {M : J → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module A (M j)]
    (l : ∀ j, M j →ₗ[A] I → A) (y : (J → I) → A) : ∃ z : MultilinearMap A M A, ∀ x, z x = ∑ σ : J → I, (∏ j, l j (x j) (σ j)) * y σ :=
  ⟨∑ σ, (MultilinearMap.mkPiRing A J (y σ)).compLinearMap fun j => .proj (σ j) ∘ₗ l j, by simp⟩

def Dat.forms (χ : Chars Kˣ ℂ_[p]) : Set (V →ₗ[ℂ_[p]] A) :=
  {Z | ∀ α ∈ D.S χ, ∀ u, Z (Chars.poly (D.T u) χ α) = (∏ j, (twist (β j.1) (.id _) χ (u j) : A)) * Z α}

structure At extends Lvl D where
  ρ : 𝒜.R →ₐ[ℂ_[p]] A
  ρ_le : ∀ f, ‖ρ f‖ ≤ ‖f‖
  ρ_b : ∀ j u, ρ (b j u) = β j.1 u

variable {D β}

theorem exists_at (h : ∀ k, AgreesWithScalarOnUnits (D.θ k) (β k)) {U} (aff : Affinoid U) (M : ℝ) : ∃ E : At D β, U ⊆ E.U ∧ M ≤ E.L := by
  obtain ⟨U, sub, aff, dense⟩ := exists_dense V D.pos D.m (aff.union (.singleton 1))
  let y : AddChar (Fin N × Fin a → ℤ) A := ⟨fun k => ∏ j, (β j.1 (uniformiserPowers Λ k j) : A), by simp [pis_zero_eq_one], by simp [uniformiserPowers_add, Finset.prod_mul_distrib]⟩
  choose C bd using fun e => (D.hol_τ (gen e)).bdd aff
  obtain ⟨L, l, l'⟩ := ((eventually_ge_atTop (max M (D.has U aff).choose)).and (eventually_all.2 fun e => eventually_ge_atTop (max (C e) ‖y (gen e)‖))).exists
  simp only [max_le_iff] at l'; rw [max_le_iff] at l
  obtain ⟨𝒜⟩ := Ann.nonempty (p := p) (J := Fin N × Fin a) ((D.has U aff).choose_spec.1.trans l.2)
  choose b on e using fun j : Fin N × Fin a => exists_on Λ (D.θ j.1) (𝒜.α.toMonoidHom.toHomUnits (.ofAdd (Pi.single j 1)))
  obtain ⟨R⟩ := Fn.nonempty p 𝒜.R aff.unif ⟨1, sub (.inr rfl)⟩
  choose η u using fun j => R.exists_is (isFam_twist aff (b j) (.id _))
  obtain ⟨ρ, eq, le⟩ := 𝒜.exists_hom y fun e => (l' e).2
  refine ⟨⟨⟨U, aff, dense, L, l.2, fun e χ m => (bd e χ m).trans (l' e).1, 𝒜, b, on, fun k => ?_, R, η, u⟩, ρ, le, fun j => (on j).map Λ (h _) ρ ?_⟩,
    fun _ m => sub (.inl m), l.1⟩
  · simp only [show ∀ j, uniformiserPowers Λ k j = pi Λ ^ k j from fun _ => rfl, map_zpow, e]
    simp only [← Units.coe_prod, ← map_zpow, ← map_prod]
    exact congrArg 𝒜.α (show (∏ j, Multiplicative.ofAdd (Pi.single j 1 : Fin N × Fin a → ℤ) ^ k j).toAdd = k by ext; simp [Pi.single_apply])
  · rw [e]; exact (eq _).trans (prod_pis_single (fun j => β j.1) j)

namespace At
variable (E : At D β) {χ : Chars Kˣ ℂ_[p]} {Z : V →ₗ[ℂ_[p]] A} {t : Chars Kˣ ℂ_[p] → V} {y y' : A}
  {z z' : MultilinearMap A (fun j : Fin N × Fin a => H (twist (β j.1) (.id _) χ)) A}

def φ (χ : Chars Kˣ ℂ_[p]) : E.R.R →+* A := E.ρ.toRingHom.comp (E.R.ev χ)

theorem cont : Continuous E.ρ := AddMonoidHomClass.continuous_of_bound E.ρ 1 (by simpa using E.ρ_le)

theorem lin (χ) : IsLin p (E.φ χ) := fun c => (congrArg E.ρ (E.R.lin χ c)).trans (isLin E.ρ c)

theorem hol (r) : UnifLim (monomials Kˣ ℂ_[p]) E.U (E.φ · r) := (E.R.hol r).map ⟨E.ρ.toLinearMap, E.cont⟩

theorem spec₀ (χ : Chars Kˣ ℂ_[p]) (j) : Spec E.ρ.toRingHom (twist (E.b j) (.id _) χ) (twist (β j.1) (.id _) χ) := ⟨(isLin E.ρ).isHom E.cont, by simp [E.ρ_b]⟩

theorem spec (m : χ ∈ E.U) (j) : Spec (E.φ χ) (E.η j) (twist (β j.1) (.id _) χ) := (E.spec₀ χ j).comp (E.u j χ m)

variable (χ Z) in
def Val (C : ∀ χ ∈ E.U, (Fin N × Fin a → Emb p K) → E.𝒜.R) (y : A) : Prop := ∃ r t, IsUnit (E.φ χ r) ∧ E.Rel r C t ∧ Z (t χ) = E.φ χ r * y

variable (Z z) in
def IsMultilinearFormOf (m : χ ∈ E.U) : Prop := ∀ w, E.Val χ Z (E.coef w) (z fun j => (E.spec m j).map (w j))

theorem exists_unit {ι : Type} {g : ι → A} (h : Ideal.span (.range g) = ⊤) : ∃ i, IsUnit (g i) := by_contra fun n =>
  (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_unique (h ▸ Ideal.span_le.2 (Set.range_subset_iff.2 (not_exists.1 n))))

variable {E} {r : E.R.R} {C C' : ∀ χ ∈ E.U, (Fin N × Fin a → Emb p K) → E.𝒜.R} (m : χ ∈ E.U)
include m

theorem chart (cl : Clear a β χ) (j) : ∃ (g : E.R.R) (s : Emb p K → H (E.η j)), IsUnit (E.φ χ g) ∧ (∀ x, ∃ d : _ → E.R.R, g • x = ∑ σ, d σ • s σ) ∧
    ∀ ψ m, IsUnit (E.φ ψ g) → Off (twist (β j.1) (.id _) ψ) ∧ ∃ b : Module.Basis (Emb p K) A (H (twist (β j.1) (.id _) ψ)), ∀ σ, b σ = (E.spec m j).map (s σ) := by
  obtain ⟨n, g, s, d, e, h⟩ := exists_charts D.hp (E.η j)
  replace h (ψ) (m : ψ ∈ E.U) := h A _ _ (E.spec m j) (E.lin ψ)
  obtain ⟨i, u⟩ := exists_unit ((h χ m).1.1 (cl.1 _))
  exact ⟨g i, s i, u, fun x => ⟨_, e i x⟩, fun ψ m u => ⟨(h ψ m).1.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) u), (h ψ m).2 i u⟩⟩

theorem span (cl : Clear a β χ) (x : ∀ j : Fin N × Fin a, H (twist (β j.1) (.id _) χ)) :
    ∃ (c : _ → Emb p K → A) (s : ∀ j, _ → H (E.η j)), x = fun j => ∑ σ, c j σ • (E.spec m j).map (s j σ) := by
  choose g s u _ h using chart m cl
  choose b e using fun j => (h j χ m (u j)).2
  exact ⟨fun j => (b j).repr (x j), s, by simp [← e]⟩

theorem exists_rel (cl : Clear a β χ) (w) : ∃ r t, IsUnit (E.φ χ r) ∧ E.Rel r (E.coef w) t := by
  obtain ⟨x, u, -⟩ := exists_res p A
  have cx : Continuous x := x.toLinearMap.continuous_of_finiteDimensional
  simp only [u]
  refine E.toLvl.exists_rel (x.toRingHom.comp (E.φ χ)) (cx.comp (E.cont.comp (E.R.continuous χ))) (fun c => (congrArg x (E.lin χ c)).trans (isLin x c))
    (fun e ne le => ?_) w
  refine (cl.2 (fun k => ∑ i, e (k, i)) (by simpa [funext_iff] using ne) fun k => ?_).map ⟨(isLin x).isHom cx, fun u => ?_⟩ (isLin x)
  · exact (Finset.single_le_sum (f := fun k => ∑ i, e (k, i)) (by simp) (Finset.mem_univ k)).trans (by simpa [Fintype.sum_prod_type] using le)
  · simp only [push_apply, prod_val, RingHom.comp_apply, map_prod, map_pow, (E.spec m _).eq]
    simp only [Fintype.prod_prod_type, Finset.prod_pow_eq_pow_sum]

variable (hZ : Z ∈ D.forms β χ)
include hZ

omit m in
theorem eigen {w} (h : Ann.Reg (D.τ χ) E.L w) (mem : ∀ f, E.𝒜.op (D.τ χ) w f ∈ D.S χ) (f) : Z (E.𝒜.op (D.τ χ) w f) = E.ρ f * Z w := by
  obtain ⟨x, -, nil⟩ := exists_res p A
  refine (E.𝒜.eigen E.ρ nil (fun e => x (E.ρ (E.𝒜.α (gen e)))) (fun e => (AlgHom.norm_apply_le_self x _).trans ((E.ρ_le _).trans
    (by simpa using E.𝒜.norm_le (gen e)))) (by simp) (Z ∘ₗ (E.𝒜.op (D.τ χ) w).1) (fun k f => ?_) f).trans ?_ <;>
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  · rw [← E.𝒜.op_mul h, Dat.τ, ContinuousLinearMap.smul_apply, map_smul, hZ _ (mem f), ← smul_mul_assoc, ← Finset.prod_smul, ← E.α_eq, map_prod]
    simp [E.ρ_b, show ∀ j, uniformiserPowers Λ (-k) j = (uniformiserPowers Λ k j)⁻¹ from fun _ => zpow_neg .., Algebra.algebraMap_eq_smul_one]
  · rw [← E.𝒜.α.map_zero_eq_one, (E.𝒜.op_spec h).1, h.zero]

theorem exists_mul (h : E.Rel r C t) (s) : ∃ t', E.Rel (s * r) C t' ∧ Z (t' χ) = E.φ χ s * Z (t χ) :=
  ⟨_, h.mul s, eigen hZ (h.reg m) (fun f => (E.R.surj (.const f)).elim fun s e => e χ m ▸ (h.mul s).mem m) _⟩

theorem Val.eq (v : E.Val χ Z C y) (h : E.Rel r C t) : Z (t χ) = E.φ χ r * y := by
  obtain ⟨s, t', u, h', e⟩ := v
  obtain ⟨_, k, q⟩ := exists_mul m hZ h s
  obtain ⟨_, k', q'⟩ := exists_mul m hZ h' r
  rw [← u.mul_right_inj, ← q, E.eq k.hol k'.hol (fun ψ m g => by rw [k.eq m g, k'.eq m g, mul_comm r]) m, q', e, mul_left_comm]

theorem Val.sum {ι : Type} (s : Finset ι) (d : ι → E.R.R) {C : ι → _} {y : ι → A} (v : ∀ i, E.Val χ Z (C i) (y i)) :
    E.Val χ Z (fun ψ m σ => ∑ i ∈ s, E.R.ev ψ (d i) * C i ψ m σ) (∑ i ∈ s, E.φ χ (d i) * y i) := by
  classical
  choose r t u h e using v
  choose t' k q using fun i => exists_mul m hZ (h i) (d i * ∏ j ∈ s.erase i, r j)
  refine ⟨∏ i ∈ s, r i, fun ψ => ∑ i ∈ s, t' i ψ, by simp [u], ⟨(UnifLim.sum _ fun i _ => (k i).hol.unif).approx, fun m g => ?_⟩, ?_⟩ <;>
    simp only [Finset.mul_sum, map_sum]
  · refine .trans (Finset.sum_congr rfl fun i n => ?_) Finset.sum_comm
    rw [(k i).eq m g, mul_assoc, s.prod_erase_mul _ n, mul_comm (d i)]; simp only [map_mul, mul_assoc]
  · exact Finset.sum_congr rfl fun i n => by rw [q, e, ← s.prod_erase_mul _ n, map_mul, map_mul]; ring

theorem exists_isMultilinearFormOf (cl : Clear a β χ) : ∃ z, E.IsMultilinearFormOf Z z m := by
  classical
  choose g s u dd h using chart m cl
  choose d hd using dd
  choose b e using fun j => (h j χ m (u j)).2
  have ex (w) : ∃ y, E.Val χ Z (E.coef w) y := let ⟨r, t, u, k⟩ := exists_rel m cl w; let ⟨y, q⟩ := u.dvd (a := Z (t χ)); ⟨y, r, t, u, k, q⟩
  choose y hy using fun σ : _ → Emb p K => ex fun j => s j (σ j)
  obtain ⟨z, hz⟩ := exists_form (fun j => (b j).equivFun.toLinearMap) y
  refine ⟨z, fun w => ?_⟩
  obtain ⟨r, t, ur, k, q⟩ := Val.sum m hZ .univ (fun σ : _ → Emb p K => ∏ j, d j (w j) (σ j)) hy
  refine ⟨r * ∏ j, g j, t, by simp [u, ur], ⟨k.hol, fun {ψ} m good => (k.eq m good).trans (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)⟩, q.trans ?_⟩ <;>
    rw [map_mul, mul_assoc] <;> refine congrArg _ ?_
  · simp only [Lvl.coef, map_prod, ← Finset.prod_mul_distrib]
    have c (j) := congrArg (fun x => D.exponentialCoordinates₂ _ ((E.u j ψ m).map x) (σ j)) (hd j (w j))
    simp only [map_sum, LinearMap.map_smulₛₗ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at c
    simp only [c, Fintype.prod_sum]
  · have c (j σ) : E.φ χ (g j) * (b j).equivFun.toLinearMap ((E.spec m j).map (w j)) σ = E.φ χ (d j (w j) σ) := by
      simpa [← e, Finsupp.single_apply] using congrArg (fun x => (b j).repr ((E.spec m j).map x) σ) (hd j (w j))
    simp only [hz, Finset.mul_sum, ← mul_assoc, map_prod, ← Finset.prod_mul_distrib, c]

theorem IsMultilinearFormOf.good (h : E.IsMultilinearFormOf Z z m) (cl : Clear a β χ) (g : Good D.n D.m χ) (on : ∀ k, AgreesWithScalarOnUnits (D.θ k) (β k)) (σ) :
    Z (D.v (χ * algHom fun _ => D.m) σ 1) = z fun j => D.Fr.exp _ (σ j) := by
  classical
  obtain ⟨z', e⟩ := exists_form (fun j : Fin N × Fin a => D.exponentialCoordinates₂ (twist (β j.1) (.id _) χ)) fun σ => Z (D.v (χ * algHom fun _ => D.m) σ 1)
  have key (w : ∀ j, H (E.η j)) : z (fun j => (E.spec m j).map (w j)) = z' fun j => (E.spec m j).map (w j) := by
    obtain ⟨r, t, u, k, q⟩ := h w
    rw [← u.mul_right_inj, ← q, k.eq m g, e, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => (eigen hZ (E.reg_v m g σ) (E.vec_mem m g σ) _).trans ?_
    rw [map_mul, mul_assoc, Lvl.coef, map_prod]
    refine congrArg (_ * ·) (congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_))
    rw [← (E.spec₀ χ j).map_map (E.u j χ m) (E.spec m j) fun _ => rfl, (D.coord_twist_eq_iff_eq_sum_exp (on _) g _ _).2 (D.map_eq (E.on j) g (E.spec₀ χ j) (isLin _) _)]; rfl
  have one (k σ) : D.exponentialCoordinates₂ (twist (β k) (.id _) χ) (D.Fr.exp _ σ) = fun τ => if τ = σ then 1 else 0 := (D.coord_twist_eq_iff_eq_sum_exp (on k) g _ _).2 (by simp)
  rw [show z = z' from MultilinearMap.ext fun x => by
    obtain ⟨c, s, rfl⟩ := span m cl x; simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, key]]
  simp [e, one, Finset.prod_boole, -Prod.forall, ← funext_iff]

set_option maxHeartbeats 600000 in
theorem IsMultilinearFormOf.perm (h : E.IsMultilinearFormOf Z z m) (cl : Clear a β χ) {E' : At D β} (sub : E.U ⊆ E'.U) (le : E.L ≤ E'.L) (h' : E'.IsMultilinearFormOf Z z' (sub m))
    (π : Fin N → Equiv.Perm (Fin a)) (c : ℂ_[p]) (sym : ∀ ψ, Good D.n D.m ψ → ∀ σ u,
      D.v (ψ * algHom fun _ => D.m) (σ ∘ Equiv.prodCongrRight π) (u ∘ Equiv.prodCongrRight π) = c • D.v (ψ * algHom fun _ => D.m) σ u)
    (x : ∀ j : Fin N × Fin a, H (twist (β j.1) (.id _) χ)) : z (fun j => x (j.1, π j.1 j.2)) = c • z' x := by
  classical
  set s := Equiv.prodCongrRight π
  obtain ⟨f, fα, bd⟩ := E'.𝒜.exists_hom (E.𝒜.α.compAddMonoidHom (.mk' (· ∘ s) fun _ _ => rfl)) fun e => (E.𝒜.norm_le (gen e ∘ s)).trans (by
    rwa [show len (gen e ∘ s) = len (gen e) from s.sum_comp fun j => (gen e j).natAbs, len_gen, pow_one])
  replace fα (k) : f (E'.𝒜.α k) = E.𝒜.α (k ∘ s) := fα k
  have cf : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 (by simpa)
  have fb (j) := (E'.on (s j)).map Λ (E.on j) f (by rw [← prod_pis_single, ← prod_pis_single, E.α_eq, E'.α_eq, fα, Pi.single_comp_equiv, s.symm_apply_apply])
  have sf (ψ : Chars Kˣ ℂ_[p]) (j) : Spec f.toRingHom (twist (E'.b (s j)) (.id _) ψ) (twist (E.b j) (.id _) ψ) := ⟨(isLin f).isHom cf, by simp [fb]⟩
  obtain ⟨G, cG, ev⟩ := E.R.exists_hom (fun ψ => f.toRingHom.comp (E'.R.ev ψ)) (fun r => ((E'.R.hol r).mono sub).map ⟨f.toLinearMap, cf⟩)
    fun ε pos => (tendsto_norm_zero.eventually_le_const pos).mono fun r q ψ _ => (bd _).trans ((E'.R.le_norm ψ r).trans q)
  simp only [RingHom.comp_apply] at ev
  have sG (j) : Spec G (E'.η (s j)) (E.η j) := ⟨IsLin.isHom (fun c => E.R.ext fun ψ m => by rw [ev _ _ m, E.R.lin, E'.R.lin, isLin f]) cG,
    fun u => E.R.ext fun ψ m => by rw [ev _ _ m, (E.u j ψ m).eq, (E'.u _ ψ (sub m)).eq, (sf ψ j).eq]⟩
  have φG (r) : E.φ χ (G r) = E'.φ χ r := (congrArg E.ρ (ev r χ m)).trans <|
    E'.𝒜.ext ⟨(E.ρ.comp f).toLinearMap, E.cont.comp cf⟩ ⟨E'.ρ.toLinearMap, E'.cont⟩ (fun k => by
      change E.ρ (f _) = E'.ρ _
      rw [fα]; simp only [← Lvl.α_eq, map_prod, At.ρ_b]; exact Fintype.prod_equiv s _ _ fun _ => rfl) _
  have key (w : ∀ j, H (E'.η j)) : z (fun j => (E'.spec (sub m) (j.1, π j.1 j.2)).map (w _)) = c • z' fun j => (E'.spec (sub m) j).map (w j) := by
    obtain ⟨r, t, u, k, q⟩ := h' w
    have rel : E.Rel (G r) (E.coef fun j => (sG j).map (w (s j))) (c • t ·) := ⟨(Approx.const c).smul E.aff (k.hol.mono sub), fun {ψ} m g => by
      rw [k.eq (sub m) g, Finset.smul_sum]
      refine Fintype.sum_bijective (· ∘ s) s.bijective.comp_right _ _ fun σ => ?_
      have vec (y) : c • E'.vec ψ σ y = E.vec ψ (σ ∘ s) (f y) := E'.𝒜.ext (c • E'.vec ψ σ) ((E.vec ψ (σ ∘ s)).comp ⟨f.toLinearMap, cf⟩) (fun k => by
        change c • E'.vec ψ σ _ = E.vec ψ _ (f _)
        rw [fα, E.vec_α m g, E'.vec_α (sub m) g, smul_comm, ← sym ψ g, ← s.prod_comp]; rfl) y
      rw [vec, map_mul, ev _ _ m, Lvl.coef, map_prod, ← s.prod_comp]
      refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun j _ => ?_))
      rw [(E.u j ψ m).map_map (sG j) ((sf ψ j).comp (E'.u _ ψ (sub m))) (ev · ψ m), ← (sf ψ j).map_map (E'.u _ ψ (sub m)) ((sf ψ j).comp (E'.u _ ψ (sub m))) fun _ => rfl,
        (D.coord_twist_eq_iff_eq_sum_exp (E.on j) g _ _).2 (D.map_eq (E'.on _) g (sf ψ j) (isLin f) _)]; rfl⟩
    rw [← u.mul_right_inj, mul_smul_comm, ← q, ← map_smul, (h _).eq m hZ rel, φG]
    exact congrArg (_ * z ·) (funext fun j => ((E.spec m j).map_map (sG j) (E'.spec (sub m) (j.1, π j.1 j.2)) φG _).symm)
  obtain ⟨d, y, rfl⟩ := span (sub m) cl x
  simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, Finset.smul_sum]
  exact (Fintype.sum_bijective (· ∘ s) s.bijective.comp_right _ _ fun σ => by rw [smul_comm, ← key, ← s.prod_comp]; rfl).symm

end At

theorem exists_transfer (on : ∀ k, AgreesWithScalarOnUnits (D.θ k) (β k)) (χ Z) (cl : Clear a β χ) (hZ : Z ∈ D.forms β χ) : ∃ z, ∀ (E : At D β) (m : χ ∈ E.U), E.IsMultilinearFormOf Z z m := by
  obtain ⟨E₀, m₀, -⟩ := exists_at on (.singleton χ) 0
  refine (At.exists_isMultilinearFormOf (m₀ rfl) hZ cl).imp fun z₀ h₀ E m => ?_
  obtain ⟨E', sub, le⟩ := exists_at on (E₀.aff.union E.aff) (max E₀.L E.L)
  rw [Set.union_subset_iff] at sub; rw [max_le_iff] at le
  obtain ⟨z, h⟩ := At.exists_isMultilinearFormOf m hZ cl
  obtain ⟨z', h'⟩ := At.exists_isMultilinearFormOf (sub.2 m) hZ cl
  rwa [show z₀ = z from MultilinearMap.ext fun x => (h₀.perm _ hZ cl sub.1 le.1 h' 1 1 (fun _ _ _ _ => (one_smul ..).symm) x).trans
    (h.perm _ hZ cl sub.2 le.2 h' 1 1 (fun _ _ _ _ => (one_smul ..).symm) x).symm]

end ArtinSoluble.L.BerkovichSpaces.AffinoidInterpolation
