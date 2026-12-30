import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Holomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Division
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.FarTwistDensity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
noncomputable section
namespace ArtinSoluble.L.Multivectors.BoundaryHolomorphy
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Fn IsLocal)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} {E : Edge p G} {Fr : ∀ v, Frame (K v)}

theorem nearHol {f : Chars G C → A} (h : E.HolNear f) : NearHol E f := let ⟨_, h⟩ := h; ⟨_, h⟩

theorem eq_of_far {f g : Chars G C → A} (hf : E.HolNear f) (hg : E.HolNear g) (full : Blk.Full loc) (k : ℕ) (ζ : Roots p ℂ_[p])
    (h : E.Far fun n δ => (∀ v, High k ((E.θ ζ n * δ).comp (loc v))) → f (up C (E.θ ζ n * δ)) = g (up C (E.θ ζ n * δ))) : ∀ᶠ χ in E.near C, f χ = g χ := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  simpa only [sub_eq_zero] using (nearHol (hf.sub hg)).eq_zero full k ζ (by simpa only [sub_eq_zero])

variable (C) in
theorem cp_eq_algebraMap (x) : Blk.cp p A x = algebraMap C A (algebraMap ℂ_[p] C x) :=
  UniformSpace.Completion.ext' (Blk.isHom_scalarMap p A).cont ((continuous_algebraMap C A).comp (continuous_algebraMap ℂ_[p] C))
    (fun a => (Blk.cp_coe_eq_algebraMap a).trans (by rw [IsScalarTower.algebraMap_apply _ C A, IsScalarTower.algebraMap_apply _ ℂ_[p] C]; rfl)) x

theorem map_P {K : PField p} [FiniteDimensional ℚ_[p] K] (W : Basic) (χ : Chars Kˣ ℂ_[p]) : algebraMap _ C (W.P p χ) = W.P p (up C χ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : ∀ σ : Emb p K, wt (up C χ) σ = algebraMap _ C (wt χ σ) :=
    wt_map (δ := χ) (algebraMap _ C) (continuous_algebraMap _ _) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) fun _ => rfl
  simp only [Basic.P, this]; simp [Basic.poly]

theorem exists_wt {K : PField p} [FiniteDimensional ℚ_[p] K] (ν : Chars Kˣ ℂ_[p]) (k : ℕ) (χ : Chars Kˣ C) (σ : Emb p K) :
    ∃ c, ∀ η : Kˣ →ₜ* Aˣ, IsLocallyConstant η → wt ⇑(η * Blk.push (Blk.cp p A) (Blk.isHom_scalarMap p A).cont ν * (∏ σ : Emb p K, Blk.emb A σ) ^ k *
      Blk.push (algebraMap C A) (continuous_algebraMap C A) χ) σ = algebraMap C A c := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : NormedAlgebra ℚ_[p] A := .restrictScalars ℚ_[p] ℂ_[p] A
  have w := fun (χ : Chars Kˣ C) (η : Kˣ →ₜ* Aˣ) h =>
    wt_map (δ := χ) (η := η) (algebraMap C A) (continuous_algebraMap _ _) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) h σ
  refine ⟨wt (up C ν) σ + k * ∑ τ : Emb p K, wt (Blk.emb C τ) σ + wt χ σ, fun η h => ?_⟩
  rw [wt_mul, wt_mul, wt_mul, wt_pow, wt_prod, wt_congr (δ := η) (δ' := ⇑(η ^ 0)) ((h.eventually_eq 1).mono fun _ e => by simp [e]), wt_pow,
    w (up C ν) (Blk.push _ _ ν) fun _ => cp_eq_algebraMap C _, w χ (Blk.push _ _ χ) fun _ => rfl]
  simp [fun τ => w (Blk.emb C τ) (Blk.emb A τ) fun _ => IsScalarTower.algebraMap_apply (PadicAlgCl p) C A _]

theorem up_comp (π : G →ₜ* G') (ν : Chars G' ℂ_[p]) : up C (ν.comp π) = (up C ν).comp π := ContinuousMonoidHom.ext fun _ => Units.ext rfl

theorem exists_tame {χ ψ : Chars G C} (e : ∀ d ∈ E.D, χ d = ψ d) : ∃ ν : Chars (G ⧸ E.D) C, χ * ν.comp E.toTame = ψ := by
  obtain ⟨μ, rfl⟩ : ∃ μ, χ * μ = ψ := mul_left_surjective χ ψ
  have k : E.D ≤ μ.toMonoidHom.ker := fun d h => by simpa using e d h
  exact ⟨⟨QuotientGroup.lift _ _ k, continuous_quot_lift _ μ.continuous⟩, congrArg (χ * ·) (ContinuousMonoidHom.ext fun _ => rfl)⟩

theorem const_of_up [NormedAlgebra ℚ_[p] C] [IsFiniteZpModule p G'] {s : Chars G C → A} {c χ} (hs : E.HolAt (c + 1) s) (m : χ ∈ E.nearSet C (c + 1)) (π : G →ₜ* G')
    (t : ∀ ν : Chars G' C, ∀ d ∈ E.D, ν.comp π d = 1) (h : ∀ ν : Chars G' ℂ_[p], s (χ * (up C ν).comp π) = s χ) (ν : Chars G' C) : s (χ * ν.comp π) = s χ := by
  obtain ⟨r, r0, r1, hν⟩ := exists_ball ν
  have aff := affinoid_ball (G := G') (C := C) r1
  have hol := (hs.unif (aff.affine χ π)).comp aff.unif (fun ν : Chars G' C => χ * ν.comp π) (fun ν h => ⟨⟨ν, h, rfl⟩, E.tame_mem (t ν) m⟩) (by
    rintro _ ⟨g, n, rfl⟩
    refine approx_iff.1 (((Approx.const ((E.t χ ^ n)⁻¹ * χ g)).mul aff (.apply (π g))).congr fun ν _ => ?_)
    simp [Edge.t, show ν (π E.γ) = 1 from t ν _ E.γ_mem, mul_assoc])
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff C _).1 fun L => ?_)
  have a : Approx (ball C .univ r) fun ν : Chars G' C => L (s (χ * ν.comp π) - s χ) := approx_iff.2 ((hol.sub (.const (s χ))).map L.toContinuousLinearMap)
  have := a.eq_zero_of_positive (p := p) (k := ℂ_[p]) (ι := Empty) (c := 0) linearIndependent_empty_type 0 r0 r1
  exact this (fun ν _ _ => by rw [h, sub_self, map_zero]) ν hν

theorem exists_seesOnly {s : Chars G C → A} (hs : E.HolNear s)
    (h : ∀ ν : Chars G ℂ_[p], (∀ d ∈ E.D, ν d = 1) → ∀ᶠ χ in E.near C, s (χ * up C ν) - s χ = 0) :
    ∃ s', SeesOnly E.D s' ∧ ∀ᶠ χ in E.near C, s χ = s' χ := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨d, hs⟩ := hs
  obtain ⟨c, zero⟩ := E.eventually_near.1 ((E.zero_uniform' (A := A) d).and (E.eventually_nearSet C (d + 1)))
  suffices k : ∀ χ ψ : Chars G C, (∀ d ∈ E.D, χ d = ψ d) → χ ∈ E.nearSet C c → ψ ∈ E.nearSet C c ∧ s ψ = s χ by
    refine ⟨(E.nearSet C c).indicator s, seesOnly_iff.2 fun χ ψ e => ?_, E.eventually_near.2 ⟨c, fun χ h => by simp [h]⟩⟩
    by_cases m : χ ∈ E.nearSet C c
    · simp [m, k χ ψ e m]
    · simp [m, mt (fun l => (k ψ χ (fun d h => (e d h).symm) l).1) m]
  intro χ ψ e m
  obtain ⟨ν, rfl⟩ := exists_tame e
  refine ⟨E.tame_mem (E.comp_toTame ν) m, const_of_up hs (zero χ m).2 E.toTame E.comp_toTame (fun ν => ?_) ν⟩
  have k := h _ (E.comp_toTame ν)
  rw [up_comp] at k
  have := (zero χ m).1 _ ((hs.tame (E.comp_toTame (up C ν))).sub hs) k
  exact sub_eq_zero.1 this

theorem exists_scalar {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    {ι : Λ →+* A} (hι : IsPoint ι) {x : E.𝔸 Λ} (hx : x.IsOver) (prim : x.Primitive) (full : Blk.Full loc) (hE : ∀ v, IsLocal E (loc v))
    {y : Chars G C → A} (hy : E.HolNear y) (k : ℕ) (ζ : Roots p ℂ_[p]) (σ : ℕ → Chars G ℂ_[p] → A) (sees : ∀ n, SeesOnly E.D (σ n))
    (h : E.Far fun n δ => (∀ v, High k ((E.θ ζ n * δ).comp (loc v))) → y (up C (E.θ ζ n * δ)) = σ n (E.θ ζ n * δ) * E.val ι x (up C (E.θ ζ n * δ))) :
    ∃ s : Chars G C → A, E.HolNear s ∧ SeesOnly E.D s ∧
      E.Far fun n δ => (∀ v, High k ((E.θ ζ n * δ).comp (loc v))) → s (up C (E.θ ζ n * δ)) = σ n (E.θ ζ n * δ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have tame : ∀ P : Chars G C → A → Prop, (E.Far fun n δ => (∀ v, High k ((E.θ ζ n * δ).comp (loc v))) → P (up C (E.θ ζ n * δ)) (σ n (E.θ ζ n * δ))) →
      E.Far fun n δ => (∀ v, High k ((E.θ ζ n * δ).comp (loc v))) → ∀ ν : Chars G ℂ_[p], (∀ d ∈ E.D, ν d = 1) →
        P (up C (E.θ ζ n * δ) * up C ν) (σ n (E.θ ζ n * δ)) := fun P h r r1 => (h r r1).mono fun n h ev δ m high ν t => by
    have e : ∀ d ∈ E.D, (E.θ ζ n * δ) d = (E.θ ζ n * (δ * ν)) d := fun d h => by simp [t d h]
    rw [← map_mul, mul_assoc, seesOnly_iff.1 (sees n) _ _ e]
    refine h ev _ (fun d h => by simpa [t d h] using m d h) fun v τ => ?_
    obtain ⟨_, l⟩ := hE v
    rw [← wt_congr (δ := (E.θ ζ n * δ).comp (loc v)) (δ' := (E.θ ζ n * (δ * ν)).comp (loc v))
      (((Units.continuous_val.tendsto 1).eventually (eventually_norm_sub_lt _ one_pos)).mono fun u h => e _ (l u h).1)]
    exact high v τ
  have tr : ∀ {f : Chars G C → A} ν, E.HolNear f → E.HolNear fun χ => f (χ * ν) := fun ν h => by simpa only [mul_comm] using h.translate ν
  have down : ∀ ν, E.FinTame ν → ∃ μ : Chars G ℂ_[p], (∀ d ∈ E.D, μ d = 1) ∧ up C μ = ν := fun ν t => by
    obtain ⟨μ, -, rfl⟩ := exists_map_eq_of_finOrder (algebraMap ℂ_[p] C) (norm_algebraMap' C) t.1
    exact ⟨μ, fun d h => Units.ext ((algebraMap ℂ_[p] C).injective ((congrArg Units.val (t.2 d h)).trans (map_one _).symm)), rfl⟩
  have far := fun {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) => E.far_of_near ζ ((E.tendsto_map (algebraMap ℂ_[p] C) (norm_algebraMap' C)).eventually h)
  have hv := (E.overFun_val (C := C) hι hx).1
  have h' := tame (fun χ a => y χ = a * E.val ι x χ) h
  obtain ⟨s, hs, spec⟩ := E.exists_holNear_ratio hι hx prim hy fun ν t =>
    (nearHol (((tr ν hy).mul hv).sub (hy.mul (tr ν hv)))).eq_zero full k ζ (far_imp h h' fun n δ a b high => by
      obtain ⟨μ, u, rfl⟩ := down ν t; rw [a high, b high μ u]; ring)
  have val := far_imp (far spec) h' fun n δ a b high => (a (σ n (E.θ ζ n * δ))).1 fun ν t => (down ν t).elim fun μ e => e.2 ▸ b high μ e.1
  obtain ⟨s', sees, e⟩ := exists_seesOnly hs fun ν t => (nearHol ((tr _ hs).sub hs)).eq_zero full k ζ
    (far_imp val (tame (s · = ·) val) fun n δ a b high => by rw [a high, b high ν t, sub_self])
  exact ⟨s', hs.congr e, sees, far_imp (far e) val fun _ _ a b high => a.symm.trans (b high)⟩

theorem alt_zero {δ : Blocks N A K} {Z : Multi δ} (alt : Alt Z) {h x : Position δ} (z : Z h = 0)
    (m : ∀ a, x a ∈ Submodule.span A (.range fun j => h ⟨a.1, a.2.1, j⟩)) : Z x = 0 := by
  classical
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (m a)
  let Y := Z.compLinearMap fun a => Fintype.linearCombination A fun j => h ⟨a.1, a.2.1, j⟩
  let J := Σ _ : V, Fin N
  let F (M : ∀ b : J, Fin (half (K b.1)) → Fin (half (K b.1)) → A) := Y fun a => M ⟨a.1, a.2.1⟩ a.2.2
  let e (b : J) := Pi.basisFun A (Fin (half (K b.1)))
  suffices k : ∀ (s : Finset J) M, (∀ b ∉ s, M b = ⇑(e b)) → F M = 0 by
    rw [← funext hc]; exact k .univ (fun b j => c ⟨b.1, b.2, j⟩) (by simp)
  intro s
  induction s using Finset.induction_on with intro M k
  | empty => obtain rfl := funext fun b => k b (by simp); simpa [F, Y, e] using z
  | insert b s _ ih =>
    have upd : ∀ [DecidableEq (Fin (half (K b.1)))] R j r, F (Function.update M b (Function.update R j r)) =
        Y (Function.update (fun a : Slot N K => Function.update M b R ⟨a.1, a.2.1⟩ a.2.2) ⟨b.1, b.2, j⟩ r) := fun R j r =>
      congrArg Y (funext fun ⟨v, i, l⟩ => by
        obtain rfl | ne := eq_or_ne ⟨v, i⟩ b
        · obtain rfl | ne := eq_or_ne l j <;> simp [*]
        · rw [Function.update_of_ne (a := (⟨v, i, l⟩ : Slot N K)) (by rintro ⟨⟩; exact ne rfl)]; simp [ne])
    let W : (Fin (half (K b.1)) → A) [⋀^Fin (half (K b.1))]→ₗ[A] A :=
      { toFun R := F (Function.update M b R)
        map_update_add' _ _ _ _ := by simp only [upd, Y.map_update_add]
        map_update_smul' _ _ _ _ := by simp only [upd, Y.map_update_smul]
        map_eq_zero_of_eq' R i j e ne := alt _ b.1 b.2 i j ne (by cases b; simp [e]) }
    rw [← Function.update_eq_self b M]
    refine DFunLike.congr_fun ((W.map_basis_eq_zero_iff (e b)).1 (ih _ fun a h => ?_)) (M b)
    obtain rfl | ne := eq_or_ne a b; · simp
    rw [Function.update_of_ne ne]; exact k a (by simp [ne, h])

theorem eq_of_hPos [IsFiniteZpModule p G'] (hp : p ≠ 2) (B : ∀ v, Blk.Bd (Fr v)) {loc' : ∀ v, (K v)ˣ →ₜ* G'} {z' : Chars G' C → ∀ δ : Blocks N A K, Multi δ}
    (an : IsAnalytic β loc z) (an' : IsAnalytic β loc' z') (π : G' →ₜ* G) (hπ : ∀ v u, π (loc' v u) = loc v u) (full : Blk.Full loc)
    (hE : ∀ v, IsLocal E (loc v)) {f : Chars G C → A} (hf : Hol f) {t}
    (h : ∀ᶠ χ in E.near C, z' (χ.comp π) _ (hPos B t (blk β loc' (χ.comp π))) - f χ * z χ _ (hPos B t (blk β loc χ)) = 0)
    (χ : Chars G C) (dis : Blk.Distinct C (blk β loc χ)) (off : ∀ v i, Off (blk β loc χ v i)) :
    z' (χ.comp π) (blk β loc χ) = f χ • z χ (blk β loc χ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨Q, _, _, _, _, q, s, -, tor⟩ := exists_torus p G
  have fac : ∀ (l : G →ₜ* Multiplicative ℚ_[p]) g, l.comp s (q g) = l g := fun l g =>
    (div_eq_one.1 ((map_div l ..).symm.trans (l.toMonoidHom.isOfFinOrder (tor g)).eq_one')).symm
  let E' : Edge p Q := .of (E.ℓ.comp s) ⊤ (.subgroup ⊤ isClosed_univ) ⟨q E.γ, trivial, (fac ..).trans_ne E.ℓ_γ⟩
  let δ (ψ : Chars Q C) := blk (blk β loc χ) (fun v => q.comp (loc v)) ψ
  have e : ∀ ψ, δ ψ = blk β loc (χ * ψ.comp q) := fun ψ => by ext; simp [δ, mul_assoc]
  have e' : ∀ ψ, δ ψ = blk β loc' ((χ * ψ.comp q).comp π) := fun ψ => by ext; simp [δ, mul_assoc, hπ]
  let Z (ψ : Chars Q C) : Multi (δ ψ) := z' ((χ * ψ.comp q).comp π) _ - f (χ * ψ.comp q) • z (χ * ψ.comp q) _
  let j (a : Slot N K) : Σ v, Fin N × Emb p (K v) := ⟨a.1, a.2.1, enum _ t a.2.2⟩
  have poly := Blk.polyOn_multilinear (δ := fun (a : Σ v, Fin N × Emb p (K v)) ψ => δ ψ a.1 a.2.1) (Z := {ψ | ∀ v i, Off (δ ψ v i)}) hp j
    (fun _ _ hU => Blk.isFam_twist hU _ _) Z (fun _ h _ => h _ _) fun U hU ψ m x hx => by
      obtain ⟨g, a, ne, o, k⟩ := an.coset hp χ q e hU m.2 m.1
      obtain ⟨g', a', ne', -, k'⟩ := an'.coset hp (χ.comp π) (q.comp π) e' hU m.2 m.1
      refine ⟨_, _, a.mul hU a', (a.smul hU (k' (fun ψ a => x a ψ) hx)).sub (a'.smul hU ((hf.affine χ q U hU).mul hU (k (fun ψ a => x a ψ) hx))),
        mul_ne_zero ne ne', fun ψ m ne => ⟨o ψ m (left_ne_zero_of_mul ne), ?_⟩⟩
      rw [mul_smul_comm, smul_comm (g' ψ), smul_smul, smul_smul, ← smul_sub]; rfl
  have one : χ * (1 : Chars Q C).comp q = χ := mul_one χ
  have dens := Blk.density_bd (φ := fun v => q.comp (loc v)) (E := E') hp (fun v => (B v).toBd₀)
    (fun l => let ⟨L, h⟩ := full l; ⟨L.comp s, fun v u => (fac ..).trans (h v u)⟩) dis
    (fun v => (hE v).imp fun _ h u l => ⟨trivial, (congrArg _ (fac ..)).trans (h u l).2⟩) poly (by
      filter_upwards [(Edge.IsHom.tendsto_affine (E := E) (E' := E') (φ := q) ⟨fun _ _ => trivial, fun _ _ => (fac ..).congr_left⟩ χ).eventually h] with ψ h _ x m
      rw [← e, ← e'] at h
      refine alt_zero (Z := Z ψ) (h := hPos B t _) (fun x v i j j' a b => by simp [Z, an.alt _ _ x v i j j' a b, an'.alt _ _ x v i j j' a b]) h
        fun a => Submodule.span_mono (Set.image_subset_iff.2 fun σ h => ?_) (m (j a))
      obtain ⟨⟨u, l⟩, rfl⟩ := (enum_bijective _).1.2 σ
      obtain rfl : u = t := by simpa [cmType, j, (enum_bijective _).2] using h
      exact ⟨l, rfl⟩) 1 (by rwa [Set.mem_setOf, e, one]) (show ∀ v i, Off (δ 1 v i) by rwa [e, one])
  have : Z 1 = 0 := MultilinearMap.ext fun x => by
    choose inv h _ using fun v => Function.bijective_iff_has_inverse.1 (enum_bijective (K v)).1
    exact (congrArg (Z 1) (funext fun a => congrArg (fun l : Bool × _ => (x ⟨a.1, a.2.1, l.2⟩ : H (δ 1 a.1 a.2.1))) (h a.1 (t, a.2.2)).symm)).trans
      (dens fun a => x ⟨a.1, a.2.1, (inv _ a.2.2).2⟩)
  have := sub_eq_zero.1 this
  rwa [e, one] at this

end ArtinSoluble.L.Multivectors.BoundaryHolomorphy
