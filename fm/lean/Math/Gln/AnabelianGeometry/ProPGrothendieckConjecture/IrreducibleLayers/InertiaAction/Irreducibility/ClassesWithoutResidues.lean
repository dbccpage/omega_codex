import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.InvariantForm

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Module Submodule
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {V W N J : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [Group N] [Fintype J] (Z : LayerPushforwardData p V W N J) {ψ ψ' : W →* ℂ_[p]}
def i0 (χ : V →* ℂ_[p]) (v c b : V → ℂ_[p]) (y : V) : ℂ_[p] := b y - (χ y - 1)⁻¹ * (v y * χ y * c y)
theorem comp_mem_continuousTwistedCocycles {z} (m : z ∈ ContinuousTwistedCocycles ψ) : z ∘ Z.φ ∈ ContinuousTwistedCocycles (ψ.comp Z.φ) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp Z.con.1, fun _ _ => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩
theorem exists_mem_Zc_not_mem_Bc_of_Ge (g : Z.IsGeneralCharacter ψ) : ∃ z ∈ ContinuousTwistedCocycles ψ, z ∉ TwistedCoboundaries ψ := by
  obtain ⟨c, n⟩ := @exists_ne _ (nontrivial_of_finrank_pos (zero_lt_two.trans_le g.2.2.1)) 0
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨c, c.2, fun o => n ((Submodule.Quotient.mk_eq_zero _).2 o)⟩
variable (k : ψ * ψ' = 1) (g : Z.IsGeneralCharacter ψ) (g' : Z.IsGeneralCharacter ψ') (pr : ∀ v ∈ ContinuousTwistedCocycles (ψ'.comp Z.φ), ∀ c ∈ ContinuousTwistedCocycles (ψ.comp Z.φ), ∃ b, IsCupProductPrimitive (ψ.comp Z.φ) v c b)
include k g g' pr
theorem sum_residues_ne_zero_of_cupProductPrimitive_key {m z} (hm : m ∈ ContinuousTwistedCocycles (ψ.comp Z.φ)) (n : ¬ ∀ j, Z.φ (Z.y j) = 1 → m (Z.y j) = 0) (hz : z ∈ ContinuousTwistedCocycles ψ') (nz : z ∉ TwistedCoboundaries ψ') : ∃ u, (∀ c ∈ ContinuousTwistedCocycles (ψ.comp Z.φ), ∀ j, Z.φ (Z.y j) = 1 → (c ∘ Z.a u - c) (Z.y j) = 0) ∧
    ∀ β, IsCupProductPrimitive (ψ.comp Z.φ) (z ∘ Z.φ) (m ∘ Z.a u - m) β → ∑ j, i0 (ψ.comp Z.φ) (z ∘ Z.φ) (m ∘ Z.a u - m) β (Z.y j) ≠ 0 := by
  classical
  by_contra! H
  have hv := comp_mem_continuousTwistedCocycles Z hz
  obtain ⟨b, hb⟩ := pr _ hv m hm
  have cm : ∀ (θ : W →* ℂ_[p]) j (s t : W), θ (Z.γ j ⁅s, t⁆) = 1 := fun θ j s t => congrArg Units.val (show θ.toHomUnits _ = 1 by simp [commutatorElement_def])
  have nw : ∀ j, ψ.comp Z.φ (Z.y j) = 1 ↔ Z.φ (Z.y j) = 1 := fun j => ⟨(g.2.2.2.2 j).1, fun o => by simp [o]⟩
  have cj := cupProductPrimitive_conj (χ := ψ.comp Z.φ) (χ' := ψ'.comp Z.φ) (MonoidHom.ext fun y => DFunLike.congr_fun k _) (mem_Zc_iff_continuous_cocycle.1 hv).2 (mem_Zc_iff_continuous_cocycle.1 hm).2 hb
  have q : ∀ s t : W, ∑ j : {j // Z.φ (Z.y j) = 1}, m (Z.y j) * z (Z.γ j ⁅s, t⁆) = 0 := fun s t => by
    obtain ⟨u, u1, u2⟩ := Z.push s t
    have e : ∀ v, Z.φ (Z.a u v) = Z.φ v := fun v => by rw [(Z.con.2.2 u).2, u1]; rfl
    obtain ⟨β, b1, b2⟩ := H u fun c o j w => by
      obtain ⟨r, r1, r2⟩ := u2 j w
      simp [r2, twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 o).2, w, r1, cm, -map_commutatorElement]
    obtain ⟨σ, hσ⟩ := Z.per u
    let F := fun y => (ψ.comp Z.φ y - 1)⁻¹ * iT (ψ.comp Z.φ) (z ∘ Z.φ) m b y
    have s1 := (Finset.sum_congr rfl fun j _ => show F (Z.a u (Z.y j)) = F (Z.y (σ j)) by
      obtain ⟨w, o⟩ := isConj_iff.1 (hσ j)
      simp only [F, ← o, (cj w _).1, (cj w _).2.1]).trans (Equiv.sum_comp σ fun j => F (Z.y j))
    have s2 := Z.sum _ (β - b ∘ Z.a u + b) fun s t => by simp [b1 s t, hb _ _, e]; ring
    rw [← Finset.sum_subtype_of_mem (s := Finset.univ.filter _) (fun j => m (Z.y j) * z (Z.γ j ⁅s, t⁆)) (p := fun j => Z.φ (Z.y j) = 1) (fun j o => (Finset.mem_filter.1 o).2) |>.symm.trans
      (Finset.sum_congr (by ext j; simpa using j.2) fun _ _ => rfl), Finset.sum_filter]
    refine .trans ?_ (sub_eq_zero.2 ((b2.trans s2.symm).trans (add_eq_left.2 (sub_eq_zero.2 s1)).symm))
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with w
    · obtain ⟨r, r1, r2⟩ := u2 j w
      have := (cj r _).2.2 ((nw j).2 w) (by simp [w, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hz).2])
      rw [← r2] at this
      simp [i0, F, e, w, this, r1, cm, -map_commutatorElement]
      ring
    · have := sub_ne_zero.2 (mt (nw j).1 w)
      simp only [i0, F, iT, MonoidHom.comp_apply, Function.comp_apply, Pi.sub_apply, Pi.add_apply, e] at this ⊢
      field_simp
      ring
  obtain ⟨j, n⟩ := not_forall.1 n
  obtain ⟨j1, n⟩ := Classical.not_imp.1 n
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 g'.2.1
  refine nz (mem_span_singleton.2 (((commutatorValues_eq_zero_iff_coboundary (mem_Zc_iff_continuous_cocycle.1 hz).2 (j := (Z.γ j).toMonoidHom) (by rw [MonoidHom.range_eq_top.2 (Z.γ j).surjective]; infer_instance) (y := (Z.γ j).symm y) (by simpa using hy)).1
    (funext fun w => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom W ℂ_[p]).comp (fun j : {j // Z.φ (Z.y j) = 1} => ψ'.comp (Z.γ j).toMonoidHom)
      fun a c o => Subtype.ext ((g'.2.2.2.2 c).2 a a.2 c.2 (congrArg (⇑) o))) (fun i => m (Z.y i) * z (Z.γ i ⁅w.1, w.2⁆)) (funext fun r => ?_) ⟨j, j1⟩)).resolve_left n)).imp fun _ => Eq.symm))
  have := q (r * w.1 * r⁻¹) (r * w.2 * r⁻¹)
  simp only [← conjugate_commutatorElement, map_mul, map_inv, twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 hz).2, cm] at this
  simpa [mul_comm, mul_left_comm, mul_assoc] using this
theorem vecMulVec_mem_span_range_no_residues {h : ℕ} {π : _ →ₗ[ℂ_[p]] Fin h → ℂ_[p]} {ρ} (F : Fr Z.a (ψ.comp Z.φ) π ρ) {z} (hz : z ∈ ContinuousTwistedCocycles ψ) (w) : vecMulVec (π (z ∘ Z.φ)) w ∈ span ℂ_[p] (Set.range ρ) := by
  have bc : ∀ z, z ∘ Z.φ ∈ TwistedCoboundaries (ψ.comp Z.φ) ↔ z ∈ TwistedCoboundaries ψ := fun z => by
    simp only [TwistedCoboundaries, mem_span_singleton]
    exact exists_congr fun s => ⟨fun o => funext (Z.con.2.1.forall.2 (congrFun o)), fun o => congrArg (· ∘ Z.φ) o⟩
  let f := π ∘ₗ LinearMap.funLeft _ _ Z.φ ∘ₗ (ContinuousTwistedCocycles ψ).subtype
  have kf : ∀ c, f c = 0 ↔ c ∈ (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ) := fun c => (F.2.2.1 _ (comp_mem_continuousTwistedCocycles Z c.2)).trans (bc _)
  let ι : TwistedFirstCohomology ψ →ₗ[ℂ_[p]] _ := liftQ _ f fun c => (kf c).2
  have rg : ∀ c ∈ ContinuousTwistedCocycles (ψ.comp Z.φ), (∀ j, Z.φ (Z.y j) = 1 → c (Z.y j) = 0) → π c ∈ ι.range := fun c m o => let ⟨d, d1, d2⟩ := Z.des ψ c m o; ⟨Submodule.Quotient.mk ⟨d, d1⟩, congrArg π d2.symm⟩
  have mr : ∀ u, ρ u ∈ span ℂ_[p] (Set.range ρ) := fun u => subset_span ⟨u, rfl⟩
  have := FiniteDimensional.of_finrank_pos (zero_lt_two.trans_le g.2.2.1)
  refine vecMulVec_mem_of_irreducible_part ι (LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ fun c => (kf c).1)) _ (fun a m b m' => (span_mul_span _ _ _).le.trans (span_mono ?_) (mul_mem_mul m m'))
    {t | ∃ u ∈ Z.M, IsActionOnCohomology ψ (Z.b u) t.1 ∧ t.2 = ρ u⁻¹} ?_ (top_unique ((span_eq_top_of_irreducible_monoid (S := {A | ∃ k ∈ (fun u => ⇑(Z.b u)) '' (Z.M : Set N), IsActionOnCohomology ψ k A}) ⟨_, ⟨1, one_mem _, rfl⟩, by simpa using gi_one⟩ ?_
      ((gi_sub (twistedCoboundaries_le_cocycles g.1) ?_).1 (by simpa using g.2.2.2.1))).ge.trans (span_mono ?_))) g.2.2.1 (fun v n => ?_) (Submodule.Quotient.mk ⟨z, hz⟩) w
  · rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, map_mul ρ u v⟩
  · rintro ⟨A, _⟩ ⟨u, m, o, rfl⟩
    refine ⟨mr _, (Submodule.Quotient.mk_surjective _).forall.2 fun c => ?_, ?_⟩
    · obtain ⟨d, d1, d2⟩ := o c
      exact ((F.2.2.2 u).2 _ (comp_mem_continuousTwistedCocycles Z c.2)).2.symm.trans ((congrArg π (funext fun y => (congrArg c.1 ((Z.con.2.2 u).2 y)).trans (congrFun d1 _).symm)).trans (congrArg ι d2).symm)
    rintro ⟨_, _⟩ ⟨u', m', -, rfl⟩ v
    obtain ⟨c, o, rfl⟩ := F.2.1 v
    obtain ⟨a1, a2⟩ := (F.2.2.2 u).2 c o
    obtain ⟨b1, b2⟩ := (F.2.2.2 u').2 c o
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← a2, ← b2, ← ((F.2.2.2 u).2 _ b1).2, ← ((F.2.2.2 u').2 _ a1).2, ← map_sub]
    refine rg _ (sub_mem ((F.2.2.2 u).2 _ b1).1 ((F.2.2.2 u').2 _ a1).1) fun j e => ?_
    obtain ⟨r, r1⟩ := isConj_iff.1 (Z.fix u m j e)
    obtain ⟨s, s1⟩ := isConj_iff.1 (Z.fix u' m' j e)
    rw [Pi.sub_apply, Function.comp_apply (g := Z.a u), Function.comp_apply (f := c ∘ _), ← r1, ← s1, twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 a1).2, twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 b1).2, Function.comp_apply, Function.comp_apply (x := Z.y j), ← r1, ← s1]
    simp [twisted_cocycle_conj (mem_Zc_iff_continuous_cocycle.1 o).2, e, mul_left_comm]
  · rintro A ⟨_, ⟨u, m, rfl⟩, o⟩ B ⟨_, ⟨v, m', rfl⟩, o'⟩
    exact ⟨_, ⟨v * u, mul_mem m' m, rfl⟩, by simpa using gi_mul o' o⟩
  · rintro _ ⟨u, -, rfl⟩
    exact kl_ex (Z.b u).toMonoidHom (Z.con.2.2 u).1 (Z.con.2.1.forall.2 fun y => ((F.2.2.2 u).1 y).symm.trans (congrArg ψ ((Z.con.2.2 u).2 y)))
  · rintro A ⟨_, ⟨u, m, rfl⟩, o⟩
    exact ⟨(A, _), ⟨u, m, o, rfl⟩, rfl⟩
  obtain ⟨m, o, rfl⟩ := F.2.1 v
  obtain ⟨z', z1, z2⟩ := exists_mem_Zc_not_mem_Bc_of_Ge Z g'
  obtain ⟨u, u1, u2⟩ := sum_residues_ne_zero_of_cupProductPrimitive_key Z k g g' pr o (mt (rg m o) n) z1 z2
  have e : ∀ c ∈ ContinuousTwistedCocycles (ψ.comp Z.φ), c ∘ Z.a u - c ∈ ContinuousTwistedCocycles (ψ.comp Z.φ) ∧ (ρ u⁻¹ - ρ 1) *ᵥ π c = π (c ∘ Z.a u - c) := fun c o =>
    ⟨sub_mem ((F.2.2.2 u).2 c o).1 o, by rw [map_sub, ((F.2.2.2 u).2 c o).2, sub_mulVec, map_one, one_mulVec]⟩
  refine ⟨_, sub_mem (mr u⁻¹) (mr 1), fun v => ?_, fun t => ?_⟩
  · obtain ⟨c, o, rfl⟩ := F.2.1 v
    exact (e c o).2 ▸ rg _ (e c o).1 (u1 c o)
  obtain ⟨s, hs⟩ := mem_span_singleton.1 ((F.2.2.1 _ (e m o).1).1 ((e m o).2.symm.trans t))
  rw [← hs] at u2
  refine u2 (fun y => s * (z' (Z.φ y) * ψ (Z.φ y))) (fun a b => ?_) (Finset.sum_eq_zero fun j _ => ?_)
  · simp only [map_mul, (mem_Zc_iff_continuous_cocycle.1 z1).2, Function.comp_apply, MonoidHom.comp_apply, Pi.smul_apply, smul_eq_mul]
    have : ψ (Z.φ a) * ψ' (Z.φ a) = 1 := DFunLike.congr_fun k _
    linear_combination s * z' (Z.φ b) * ψ (Z.φ b) * this
  by_cases w : Z.φ (Z.y j) = 1
  · simp [i0, w, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 z1).2]
  · have := sub_ne_zero.2 (mt (g.2.2.2.2 j).1 w)
    simp only [i0, MonoidHom.comp_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
end ProPGrothendieck.IR.LogKillsPowerClasses
