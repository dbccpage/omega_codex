import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.DifferentialTransport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology

namespace Tower
variable {C B B' : Type} {P : ProfiniteGrp.{0}} [NormedField C] [NormedCommRing B] [NormedAlgebra C B]
  [MulSemiringAction P B] [SMulCommClass P C B] [NormedCommRing B'] [NormedAlgebra C B']
  [MulSemiringAction P B'] [SMulCommClass P C B'] (T : Tower C P B) (T' : Tower C P B')

def graph (N : OpenNormalSubgroup P) : Submodule C (B × B') where
  carrier := {x | ∃ β, HasRatio T.α₀ N.toSubgroup β x.1 ∧ HasRatio T'.α₀ N.toSubgroup β x.2}
  zero_mem' := ⟨0, .zero, .zero⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, a.add a', b.add b'⟩
  smul_mem' := fun c _ ⟨_, a, b⟩ => ⟨_, a.smul c, b.smul c⟩

variable {T T'} {N : OpenNormalSubgroup P} {m : ℕ}

theorem smul_eq_of_mem_pow {x : B × B'} (hx : x ∈ T.graph T' N ^ m) {γ : P} (hγ : γ ∈ N) :
    γ • x.1 = x.1 ∧ γ • x.2 = x.2 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨smul_algebraMap γ c, smul_algebraMap γ c⟩
  | add x y _ _ _ h h' => simp [h, h']
  | mem_mul s hs _ x _ h => obtain ⟨β, a, b⟩ := hs; simp [h, a.2 γ hγ, b.2 γ hγ]

variable [IsIsometricSMul P B'] [IsUltrametricDist B']
  (hP : ∀ M : OpenNormalSubgroup P, ∃ (n : ℕ) (e : Fin n → P) (β : Fin n → P → C), IsDualBasis M.toSubgroup e β)
include hP

theorem tendsto_mul_of_equivariant {ι : Type} {l : Filter ι} {U : Subalgebra C B} {α : P → C} {e : B}
    (hα : IsCharacter ⊤ α) (he : ∀ γ : P, γ • e = e)
    (hU : ∀ β (w : B), HasRatio T.α₀ N.toSubgroup β w →
      e * w ∈ U ∧ IsCoboundary N.toSubgroup U fun γ => β γ • 1 - α γ • (e * w))
    (κ : B →ₗ[C] ι → B') (hκ : ∀ γ ∈ N, ∀ x ∈ U, Tendsto (γ • κ x - κ (γ • x)) l (𝓝 0)) {y : B'}
    (hy : (0, y) ∈ T.graph T' N ^ m) : Tendsto (y * κ 1 ·) l (𝓝 0) := by
  obtain ⟨b, -, -, hb⟩ := T'.exists_ratio N α (hα.mono le_top)
  obtain ⟨_, _, _, basis⟩ := hP N
  suffices ∀ x ∈ T.graph T' N ^ m, e ^ m * x.1 ∈ U ∧
    Tendsto (fun i => x.2 * κ 1 i - b ^ m * κ (e ^ m * x.1) i) l (𝓝 0) by simpa using (this _ hy).2
  clear hy
  intro x hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap c => simpa [Algebra.algebraMap_eq_smul_one, tendsto_const_nhds] using U.smul_mem U.one_mem c
  | add x y _ _ _ h h' =>
    simpa [mul_add, add_mul, add_sub_add_comm] using And.intro (add_mem h.1 h'.1) (h.2.add h'.2)
  | mem_mul s hs m x hx ih =>
    obtain ⟨β, hw, hw'⟩ := hs
    obtain ⟨mem, z, hzU, hz⟩ := hU β _ hw
    obtain ⟨z₁, -, hz₁⟩ := hw'.3
    obtain ⟨z₂, -, hz₂⟩ := hb.3
    have inv (γ) (hγ : γ ∈ N) : γ • (e ^ m * x.1) = e ^ m * x.1 := by simp [he, smul_eq_of_mem_pow hx hγ]
    rw [Prod.fst_mul, pow_succ', mul_mul_mul_comm]
    generalize e ^ m * x.1 = φ at ih inv
    have h₁ (γ hγ) := hκ γ hγ φ ih.1
    have h₂ (γ hγ) := hκ γ hγ _ (mul_mem mem ih.1)
    have key : Tendsto (fun i => s.2 * κ φ i - b * κ (e * s.1 * φ) i) l (𝓝 0) := by
      refine T'.tendsto_zero basis (x := fun i => κ (z * φ) i - z₁ * κ φ i + z₂ * κ (e * s.1 * φ) i)
        (fun γ hγ => ?_) fun γ hγ => ?_
      · convert ((h₁ γ hγ).const_mul s.2).sub ((h₂ γ hγ).const_mul b) using 2
        · simp [smul_sub, inv γ hγ, hw.2 γ hγ, hw'.2 γ hγ, hb.2 γ hγ, he, mul_sub, sub_sub_sub_comm]
        · simp
      · convert ((hκ γ hγ _ (mul_mem hzU ih.1)).sub ((h₁ γ hγ).const_mul (γ • z₁))).add
          ((h₂ γ hγ).const_mul (γ • z₂)) using 2
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_sub, smul_add, smul_mul', inv γ hγ, hw.2 γ hγ,
            he, eq_add_of_sub_eq (hz γ hγ), eq_add_of_sub_eq (hz₁ γ hγ), eq_add_of_sub_eq (hz₂ γ hγ), add_mul,
            sub_mul, Algebra.smul_mul_assoc, one_mul, map_add, map_sub, map_smul]
          simp only [Algebra.smul_def]
          ring
        · simp
    refine ⟨mul_mem mem ih.1, ?_⟩
    convert (ih.2.const_mul s.2).add (key.const_mul (b ^ m)) using 2
    · rw [Prod.snd_mul, pow_succ]; ring
    · simp

variable [IsIsometricSMul P B] [IsUltrametricDist B] [NormOneClass B]
  (h : ∀ (M : OpenNormalSubgroup P) β, HasRatio T.α₀ M.toSubgroup β (0 : B) → HasRatio T'.α₀ M.toSubgroup β (0 : B'))
include h

omit [IsIsometricSMul P B'] [IsUltrametricDist B'] in
theorem exists_tendsto_cocycle {u : B →ₗ[C] B} {ι : P → B →ₗ[C] C} (hu : ∀ x, u x ∈ T.U ∧ u x - x ∈ T.V)
    (hι : ∀ γ x, γ • u x = ι γ x • 1 + u (γ • x)) {y : B'} (hy : (0, y) ∈ T.graph T' N ^ m) :
    ∃ f : B →ₗ[C] OpenNormalSubgroup P → B', ∀ γ ∈ N, ∀ x, Tendsto (γ • f x - f (γ • x)) atBot (𝓝 (-(ι γ x • y))) := by
  obtain ⟨θ, θconj, θratio⟩ := T.exists_transport hP T' h
  replace θratio (β w w') (h : HasRatio T.α₀ N.toSubgroup β w) (h' : HasRatio T'.α₀ N.toSubgroup β w') :
      Tendsto (θ w) atBot (𝓝 w') := by simpa using (θratio N β w w' h h').const_sub w'
  obtain ⟨b, -, -, hb⟩ := T'.exists_ratio N _ (T.isCharacter.mono le_top)
  have one (s) (hs : s ∈ T.graph T' N) : ∃ f : B →ₗ[C] OpenNormalSubgroup P → B', ∀ γ ∈ N, ∀ x,
      Tendsto (γ • f x - f (γ • x)) atBot (𝓝 (ι γ (s.1 * x) • b - ι γ x • s.2)) := by
    obtain ⟨β, hw, hw'⟩ := hs
    refine ⟨θ ∘ₗ (u ∘ₗ .mulLeft C s.1 - .mulLeft C s.1 ∘ₗ u), fun γ hγ x => ?_⟩
    have := θconj γ (u (s.1 * x) - s.1 * u x) (sub_mem (hu _).1 (mul_mem (T.ratio_mem hw).1 (hu _).1)) (by
      convert sub_mem (mul_mem T.inv_mem (hu (s.1 * x)).2) (mul_mem (T.ratio_mem hw).2 (hu x).2) using 1
      ring)
    convert this.add (((θratio _ _ _ (.self hb.1) hb).const_smul (ι γ (s.1 * x))).sub
      ((θratio _ _ _ hw hw').const_smul (ι γ x))) using 2
    · simp [smul_sub, hι, hw.2 γ hγ, mul_add]
      ring
    · simp
  have all (m : ℕ) (s) (hs : s ∈ T.graph T' N ^ m) : ∃ f : B →ₗ[C] OpenNormalSubgroup P → B', ∀ γ ∈ N, ∀ x,
      Tendsto (γ • f x - f (γ • x)) atBot (𝓝 (ι γ (s.1 * x) • b ^ m - ι γ x • s.2)) := by
    induction hs using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      refine ⟨0, fun γ _ x => ?_⟩
      convert tendsto_const_nhds (X := B') using 2
      simp [Algebra.algebraMap_eq_smul_one]
      module
    | add s s' _ _ _ h h' =>
      obtain ⟨f, hf⟩ := h
      obtain ⟨f', hf'⟩ := h'
      refine ⟨f + f', fun γ hγ x => ?_⟩
      convert (hf γ hγ x).add (hf' γ hγ x) using 2
      · simp [add_sub_add_comm]
      · simp [add_mul]
        module
    | mem_mul s hs m s' hs' ih =>
      obtain ⟨f, hf⟩ := one s hs
      obtain ⟨f', hf'⟩ := ih
      obtain ⟨β, -, hw⟩ := hs
      refine ⟨b ^ m • f ∘ₗ .mulLeft C s'.1 + s.2 • f', fun γ hγ x => ?_⟩
      convert ((hf γ hγ (s'.1 * x)).const_mul (b ^ m)).add ((hf' γ hγ x).const_mul s.2) using 2
      · simp [hb.2 γ hγ, hw.2 γ hγ, smul_eq_of_mem_pow hs' hγ, mul_sub, add_sub_add_comm]
      · simp only [Prod.fst_mul, Prod.snd_mul, mul_assoc, Algebra.smul_def, pow_succ]
        ring
  simpa using all m _ hy

theorem sq_eq_zero_of_mem_pow {y : B'} (hy : (0, y) ∈ T.graph T' N ^ m) : y ^ 2 = 0 := by
  have := nonempty_openNormalSubgroup P
  have := NormOneClass.nontrivial (G := B)
  obtain ⟨u, hu⟩ := exists_linear_selection
    (T.U.toSubmodule.comap (.snd C B B) ⊓ T.V.toSubmodule.comap (.snd C B B - .fst C B B))
  replace hu (x) : u x ∈ T.U ∧ u x - x ∈ T.V := (T.split x).elim (hu x)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one C (one_ne_zero (α := B))
  have const {x} (hU : x ∈ T.U) (hV : x ∈ T.V) : x = ℓ x • 1 := by
    obtain ⟨c, rfl⟩ := T.exists_constant hU hV
    simp [hℓ]
  obtain ⟨ι, ι_eq⟩ : ∃ ι : P → B →ₗ[C] C, ∀ γ x, ι γ x = ℓ (γ • u x - u (γ • x)) :=
    ⟨fun γ => ℓ ∘ₗ (DistribSMul.toLinearMap C B γ ∘ₗ u - u ∘ₗ DistribSMul.toLinearMap C B γ), fun _ _ => rfl⟩
  have hι (γ : P) (x) : γ • u x = ι γ x • 1 + u (γ • x) := eq_add_of_sub_eq <| ι_eq γ x ▸
    const (sub_mem (T.smul_mem_U γ _ (hu x).1) (hu _).1)
      (by simpa [smul_sub] using sub_mem (T.smul_mem_V γ _ (hu x).2) (hu (γ • x)).2)
  obtain ⟨f, hf⟩ := exists_tendsto_cocycle hP h hu hι hy
  have side (U : Subalgebra C B) (e : B →ₗ[C] B) (mem : ∀ x ∈ U, e x ∈ T.U ∧ e x ∈ T.V)
      (he : ∀ (γ : P) x, γ • u x - u (γ • x) = γ • e x - e (γ • x)) :
      ∃ κ : B →ₗ[C] OpenNormalSubgroup P → B', (∀ x i, κ x i = f x i + ℓ (e x) • y) ∧
        ∀ γ ∈ N, ∀ x ∈ U, Tendsto (γ • κ x - κ (γ • x)) atBot (𝓝 0) := by
    obtain ⟨κ, hκ⟩ : ∃ κ : B →ₗ[C] OpenNormalSubgroup P → B', ∀ x i, κ x i = f x i + ℓ (e x) • y :=
      ⟨f + (ℓ ∘ₗ e).smulRight fun _ => y, fun _ _ => rfl⟩
    refine ⟨κ, hκ, fun γ hγ x hx => (tendsto_sub_nhds_zero_iff.2 (hf γ hγ x)).congr fun i => ?_⟩
    have inv : γ • e x = e x := by rw [const (mem x hx).1 (mem x hx).2, smul_comm, smul_one]
    have γy : γ • y = y := (smul_eq_of_mem_pow hy hγ).2
    rw [ι_eq, he, inv]
    simp only [Pi.sub_apply, Pi.smul_apply, hκ, smul_add, smul_comm γ (_ : C), γy, map_sub, sub_smul]
    ring
  obtain ⟨κ, eq, hκ⟩ := side T.U (u - .id) (fun x hx => ⟨T.U.sub_mem (hu x).1 hx, (hu x).2⟩) fun γ x => by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, smul_sub, sub_sub_sub_cancel_right]
  obtain ⟨κ', eq', hκ'⟩ := side T.V u (fun x hx => ⟨(hu x).1, by simpa using add_mem (hu x).2 hx⟩) fun _ _ => rfl
  have hU := tendsto_mul_of_equivariant (T := T) (N := N) (U := T.U) (e := 1) hP T.isCharacter smul_one
    (fun β w h => by rw [one_mul]; exact ⟨(T.ratio_mem h).1, T.isCoboundary_U h⟩) κ hκ hy
  have hV := tendsto_mul_of_equivariant (T := T) (N := N) (U := T.V) hP T.hasRatio.1 T.smul_inv
    (fun β w h => ⟨(T.ratio_mem h).2, T.isCoboundary_V h⟩) κ' hκ' hy
  simpa [← mul_sub, eq, eq', hℓ, sub_smul, sq] using hV.sub hU

end Tower

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
