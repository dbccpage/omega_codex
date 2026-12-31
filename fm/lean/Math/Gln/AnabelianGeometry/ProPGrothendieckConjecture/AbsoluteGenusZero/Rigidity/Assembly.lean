import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem rg_of_rigidity_parts (ly : LayersGenusZero) (bm : MotiveConstantFieldExtension) (he : LocalGroupMapsToExtension) (ra : RigidityConstants) (rb : RigidityRoot) (rc : RigidityPreservedData) (rd : RigidityCharacterPart) (re : RgE) : CoordinateSystemRigidity := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka ta F _ _ _ M C h w mc fm ln mt O a b c L D e Z ψ l tp fd lo wd hD hψ x γ g α og pa xr a1 x1 kα kx
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨le, st, hr⟩ := rb p n P X.S F M C h p2 mc u w ζ O a b c D e ψ _ fm l tp hD hψ rfl
  obtain ⟨c₁, c₂⟩ := rc p n P X.S F M C h p2 mc u w ζ O a b c fm l tp
  obtain ⟨c₀, c₁⟩ := c₁ _ ψ hψ
  obtain ⟨gx, gD⟩ := c₂ γ g α og xr kα
  replace gD : ∀ v ∈ D, g v = v := fun v i => by obtain ⟨d, -, rfl⟩ := hD v i; exact gD d
  obtain ⟨q₀, qO, hq⟩ : ∃ q ∈ O, ψ q = -1 := by
    obtain ⟨v, i, j⟩ := wd.2.1
    obtain ⟨d, k, rfl⟩ := hD v i
    refine c₀ d ?_
    simp only [k, i, if_true, if_false]
    exact PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun v => j ((PadicInt.norm_int_lt_one_iff_dvd _).1 v)))
  obtain ⟨s₀, rfl⟩ := mc.2.2.1 q₀
  clear c₀ c₂
  generalize wn u w O a b c = t at *
  filter_upwards [ra p L D e Z p2 ln fd wd] with m hm θ hθ
  have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have pz := ta.prim m
  obtain ⟨k, ζ', Lk, e₁, Dk, T⟩ := hm _ pz
  obtain ⟨y, y0, hy, ku⟩ := hr m
  obtain ⟨e1, e2, e3, e4⟩ := re p n P X.S F M C h p2 mc O t y _ (ζ m) (fun q => (ψ q).appr m) D e n0 pz y0 hy st ku
  obtain ⟨O', rfl⟩ : ∃ O' : OpenSubgroup P, O'.toSubgroup = O := ⟨⟨O, (ly p n P X.S O l).1.1⟩, rfl⟩
  obtain ⟨χ, lc, hχ, kχ⟩ := exists_locallyConstant_character_pow_appr O' hψ.1 hψ.2.1 hθ
  have tr : ∀ a b, θ ^ a = θ ^ b ↔ ζ m ^ a = ζ m ^ b := fun a b => (primitiveRoot_pow_eq_pow_iff_zmod_eq hθ n0).trans (primitiveRoot_pow_eq_pow_iff_zmod_eq pz n0).symm
  have m1 : (((ψ (h s₀)).appr m + 1 : ℕ) : ZMod (p ^ m)) = (0 : ℕ) := by rw [Nat.cast_add, cast_appr_eq_toZModPow, hq]; simp
  have t1 : θ * χ ⟨h s₀, qO⟩ = 1 := by rw [hχ, ← pow_succ', (primitiveRoot_pow_eq_pow_iff_zmod_eq hθ n0).2 m1, pow_zero]
  obtain ⟨cv, Δ, H, η, τ, Φ, hΔ, hH, hη, inj, eq, rg, sy⟩ := rd p n P X.S F M C h p2 mc O' χ (fun _ => (PadicAlgCl p)⟮t, y⟯) θ ⟨h s₀, qO⟩ lc
    (le.trans (adjoin.mono _ _ _ (by simp))) (fun s => Iff.trans ⟨fun ⟨v, i⟩ => i ▸ ⟨v.1.2, by rw [← pow_zero (ζ m), ← tr, ← hχ, pow_zero]; exact v.2⟩,
      fun ⟨i, j⟩ => ⟨⟨⟨_, i⟩, by rw [MonoidHom.mem_ker, hχ, ← pow_zero θ, tr, pow_zero]; exact j⟩, rfl⟩⟩ (e1 s)) t1 fun d => ⟨_, hχ d⟩
  have kΔ : ∀ β : CuspidalAut X.S, β.1.2.1 = 1 → CuspidalAut.PreservesLayerAndCuspClasses β O'.toSubgroup → β ∈ Δ := fun β i j => (hΔ β).2 fun q => ⟨⟨_, (c₁ β i j q q.2).1⟩, rfl, by rw [hχ, hχ, (c₁ β i j q q.2).2]⟩
  have aΔ := kΔ α a1 kα
  have xΔ := kΔ _ x1 kx
  suffices ∃ c : ℂ_[p], ∀ l, η ⟨α, aΔ⟩ l = c • η ⟨_, xΔ⟩ l by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun l i z zO zd => ?_⟩
    obtain ⟨i₁, i₂, i₃, i₄⟩ := i _ rfl
    have N : ∀ v : χ.ker, v.1.1 ∈ {z | z ∈ O'.toSubgroup ∧ (p : ℤ_[p]) ^ m ∣ ψ z} := fun v => ⟨v.1.2, (kχ _).1 v.2⟩
    have lH : (fun v : χ.ker => l v.1.1) ∈ H := (hH _).2 ⟨⟨i₁.comp_continuous (by fun_prop) N, fun v v' => i₂ _ (N v) _ (N v'), fun v ⟨I, j, j'⟩ => by
      rcases j with rfl | ⟨i, q, rfl⟩
      · have := i₂ _ (N 1) _ (N 1)
        exact (congrArg l j').trans (by simpa using this)
      · obtain ⟨s, j'⟩ := j'
        have := i₃ ⟨fun t => q * X.S.c i (ofAdd t) * q⁻¹, i, q, fun _ => rfl⟩ s.toAdd (j'.symm ▸ N v :)
        exact (congrArg l j').symm.trans this⟩, fun d v => hχ d ▸ i₄ _ d.2 _ (N v)⟩
    obtain ⟨z₁, j₁, k₁⟩ := (hΔ _).1 (mul_mem (inv_mem aΔ) xΔ) ⟨z, zO⟩
    obtain ⟨z₂, j₂, k₂⟩ := (hΔ _).1 xΔ ⟨z, zO⟩
    have k₀ := (kχ ⟨z, zO⟩).2 zd
    have := congrFun (congrArg Subtype.val (hc ⟨_, lH⟩)) ⟨z₂, k₂.trans k₀⟩
    rw [hη _ _ ⟨z₁, k₁.trans k₀⟩ _ (by simp [j₁, j₂]), Submodule.coe_smul, Pi.smul_apply, hη _ _ ⟨⟨z, zO⟩, k₀⟩ _ j₂] at this
    exact (congrArg l j₁).symm.trans this
  by_cases H0 : H = ⊥
  · exact ⟨0, fun l => by subst H0; exact Subsingleton.elim _ _⟩
  obtain ⟨f, π, cf, op, hf⟩ := he p n K Ω P E X p2 κ ι u ζ ka ta F M C h w mc fm L k t Lk le lo
  obtain ⟨d, hd, dc⟩ := e4 k s₀ qO
  have fk : ∀ (δ : F ≃ₐ[k⟮t⟯] F), ∀ v ∈ k, π δ v = v := fun δ v i => (algebraMap _ F).injective (((hf δ).1 v).symm.trans (δ.commutes ⟨_, k⟮t⟯.algebraMap_mem ⟨v, i⟩⟩))
  have e5 := fun δ : F ≃ₐ[k⟮t⟯] F => e2 _ _ (hf δ).1 (δ.commutes ⟨t, mem_adjoin_simple_self _ _⟩) fun v i => fk δ v (Dk v i)
  have fΔ : ∀ δ, f δ ∈ Δ.comap κ := fun δ => (hΔ _).2 fun q =>
    have := (e5 δ).2 (fk δ _ (e₁ ▸ ζ'.2)) _ (hf δ).2.2 q q.2
    ⟨⟨_, this.1⟩, rfl, by rw [hχ, hχ, tr]; exact this.2⟩
  obtain ⟨r₁, r₂⟩ := rg ⟨_, fΔ d⟩ (e3 s₀ _ _ hd (hf d).2.2)
  have cl : Subfield.closure (Set.range χ) = Subfield.closure {θ} := le_antisymm
    (Subfield.closure_le.2 (by rintro _ ⟨q, rfl⟩; rw [hχ]; exact pow_mem (Subfield.subset_closure (Set.mem_singleton _)) _))
    (Subfield.closure_le.2 (by rintro _ rfl; rw [eq_inv_of_mul_eq_one_left t1]; exact inv_mem (Subfield.subset_closure ⟨_, rfl⟩)))
  have kj : ∀ (v : E) (q q' : P), X.j q' = v * X.j q * v⁻¹ ↔ q' = (κ v).1.1 q := fun v q q' => by rw [← (ka.1 v).1]; exact X.inj.eq_iff
  obtain ⟨c, hc⟩ := exists_smul_of_commute bm p2 (T θ hθ) (X.π.toMonoidHom.comp (Δ.comap κ).subtype) (η.comp (κ.subgroupComap Δ)) ι
    (fun i => cl ▸ mt O' χ (Δ.comap κ) H _ lc (fun v => (hΔ _).trans (by simp only [kj])) hH (fun v l q q' j => hη _ l q q' ((kj _ _ _).1 j)) H0 i)
    (d := d) (f.codRestrict _ fΔ) π (fun δ => τ ⟨_, fΔ δ⟩) Φ rfl cv hy (funext fun v => (algebraMap _ F).injective (((hf d).1 v).symm.trans (dc v)))
    (by
      have := congrArg (ζ m • ·) (ku s₀ qO)
      rwa [smul_smul, ← pow_succ', (primitiveRoot_pow_eq_pow_iff_zmod_eq pz n0).2 m1, pow_zero, one_smul, ← hd, Algebra.smul_def, ← e₁] at this)
    (fun δ => Fin.forall_fin_one.2 ⟨(hf δ).1, (e5 δ).1, sy ⟨_, fΔ δ⟩ _ (hf δ).2.2⟩) (cf.subtype_mk _) op (fun δ => (hf δ).2.1) inj r₁ (fun δ => eq _) ⟨x, xΔ⟩ g pa
    (s := fun _ => γ) (Fin.forall_fin_one.2 ⟨og, (e2 γ g og gx gD).1, sy ⟨α, aΔ⟩ γ xr⟩) (r₂ _)
  exact ⟨c, fun l => inj ((eq _ l).trans ((hc l).trans (Φ.map_smul c _).symm))⟩
end ProPGrothendieck.AbsoluteGenusZero
