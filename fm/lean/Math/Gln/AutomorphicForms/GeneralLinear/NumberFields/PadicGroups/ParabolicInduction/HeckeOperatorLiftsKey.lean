import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.EntireFunctionLemmasKey

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.MackeyLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open TensorProduct (mapIncl)
open LinearMap (trace)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n m m' : ℕ} {e : Level v} {L : Pairs.Place v}
variable (e n) in
abbrev FixedVectorOperatorFamily : Type 1 := ∀ π : Adm v n, Module.End ℂ (π.fixed e)
def Hecke (X : FixedVectorOperatorFamily n e) : Prop := ∃ ν : GLv v n →₀ ℂ, ∀ (π : Adm v n) (x : π.fixed e), (X π x : π.V) = comb π.ρ ν x
variable (L n e) in
def Top (k : ℕ) : FixedVectorOperatorFamily n e := fun π => π.HeckeOnFixed e L k
variable (e) in
def avgOp (μ : GLv v n →₀ ℂ) : FixedVectorOperatorFamily n e := fun π => π.toFixed e ∘ₗ comb π.ρ μ ∘ₗ (π.fixed e).subtype
section
omit [AdeleTopologyProperties K]
theorem Hecke.one : Hecke (1 : FixedVectorOperatorFamily n e) := ⟨.single 1 1, fun π x => by simp⟩
theorem Hecke.mul {X Y : FixedVectorOperatorFamily n e} (a : Hecke X) (b : Hecke Y) : Hecke (X * Y) := have ⟨ν, c⟩ := a; have ⟨μ, d⟩ := b
  ⟨conv ν μ, fun π x => by rw [comb_conv, Pi.mul_apply, Module.End.mul_apply, c, d, Module.End.mul_apply]⟩
theorem Hecke.pow {X : FixedVectorOperatorFamily n e} (a : Hecke X) : ∀ k, Hecke (X ^ k)
  | 0 => pow_zero X ▸ .one
  | k + 1 => pow_succ X k ▸ (a.pow k).mul a
theorem Hecke.trace {X : FixedVectorOperatorFamily n e} (a : Hecke X) : ∃ (ν : _) (h : Adm.Keeps e ν), ∀ π : Adm v n, π.trace h = trace ℂ _ (X π) := have ⟨ν, c⟩ := a
  ⟨ν, fun π x hx => c π ⟨x, hx⟩ ▸ (X π ⟨x, hx⟩).2, fun π => congrArg _ (LinearMap.ext fun x => Subtype.ext (c π x).symm)⟩
theorem hecke_of {ν : GLv v n →₀ ℂ} (h : Adm.Keeps e ν) : Hecke fun π => (comb π.ρ ν).restrict (h π) := ⟨ν, fun _ _ => rfl⟩
theorem hecke_avg (μ : GLv v n →₀ ℂ) : Hecke (avgOp e μ) := by
  choose d _ hd using fun g : GLv v n => e.exists_conj g
  obtain ⟨d₀, h₀⟩ := Level.exists_le_finite (μ.support.finite_toSet.image d)
  obtain ⟨ν, -, -, -, h⟩ := s_means _ (e.sub n) (d₀.opn n) (e.compact n)
  refine ⟨conv ν μ, fun π x => ?_⟩
  rw [comb_conv]
  exact (π.avg_apply e _).trans (h _ π.ρ _ (comb_mem (S := π.fixed d₀) fun g hg => Fixed.move x.2 fun κ hκ => hd g κ (Level.mono (h₀ _ ⟨g, hg, rfl⟩) hκ))).1
theorem hecke_top (k : ℕ) : Hecke (Top n e L k) := by
  convert hecke_avg (e := e) (n := n) (.single (blockScalarDiagonal k L.ϖ) (half v n k))
  ext π x; simp [Top, avgOp, Adm.T_eq]
theorem top_self (τ : Irr v n) : Top n e L n τ.toAdm = τ.central L.ϖ • 1 := by
  ext x; simp [Top, Adm.T_eq, half_of_le, Irr.scalarMatrix_action_eq_central_smul, τ.avg_of_fixed e x.2]

variable (h : m + m' = n)
def Res (π : Adm v n) (τ : Irr v m) (τ' : Irr v m') (ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V) (ℓ' : π.fixed e →ₗ[ℂ] τ.fixed e ⊗[ℂ] τ'.fixed e) : Prop :=
  π.IsJacquet h τ τ' ℓ ∧ ∀ x, mapIncl _ _ (ℓ' x) = ℓ x
def Lift (X : FixedVectorOperatorFamily n e) (X₁ : FixedVectorOperatorFamily m e) (X₂ : FixedVectorOperatorFamily m' e) : Prop :=
  ∀ π (τ : Irr v m) (τ' : Irr v m') ℓ ℓ', Res h π τ τ' ℓ ℓ' → ∀ x, ℓ' (X π x) = TensorProduct.map (X₁ τ.toAdm) (X₂ τ'.toAdm) (ℓ' x)
variable {h} {X Y : FixedVectorOperatorFamily n e} {X₁ Y₁ : FixedVectorOperatorFamily m e} {X₂ Y₂ : FixedVectorOperatorFamily m' e}
theorem Lift.mul (a : Lift h X X₁ X₂) (b : Lift h Y Y₁ Y₂) : Lift h (X * Y) (X₁ * Y₁) (X₂ * Y₂) := fun π τ τ' ℓ ℓ' r x => by
  simp only [Pi.mul_apply, TensorProduct.map_mul, Module.End.mul_apply, a π τ τ' ℓ ℓ' r, b π τ τ' ℓ ℓ' r]
theorem Lift.pow (a : Lift h X X₁ X₂) : ∀ k, Lift h (X ^ k) (X₁ ^ k) (X₂ ^ k)
  | 0 => fun _ _ _ _ _ _ _ => by simp [TensorProduct.map_one]
  | k + 1 => by simpa only [pow_succ] using (a.pow k).mul a
theorem incl_inj (τ : Irr v m) (τ' : Irr v m') : Function.Injective (mapIncl (τ.fixed e) (τ'.fixed e)) := Module.Flat.tensorProduct_mapIncl_injective_of_right _ _
theorem Res.top {π : Adm v n} {τ τ' ℓ} {ℓ' : π.fixed e →ₗ[ℂ] _} (r : Res h π τ τ' ℓ ℓ') (x) : ℓ' (Top n e L m π x) = τ.central L.ϖ • ℓ' x := incl_inj τ τ' (by
  rw [map_smul, r.2, r.2, Top, Adm.coe_heckeOnFixed, JacquetExponents.apply_T (JacquetInducedEmbedding.eigenmap_of_jacquet L r.1) x.2])
theorem lift_top : Lift h (Top n e L m) (Top m e L m) 1 := fun π τ τ' ℓ ℓ' r x => by
  rw [r.top, top_self, TensorProduct.map_smul_left, Pi.one_apply, TensorProduct.map_one]; rfl
variable (e L) in
include L in
theorem exists_res {π : Adm v n} {τ τ' ℓ} (j : π.IsJacquet h τ τ' ℓ) (h0 : ℓ ≠ 0) : ∃ ℓ' : π.fixed e →ₗ[ℂ] _, Res h π τ τ' ℓ ℓ' ∧ Function.Surjective ℓ' := by
  have a (x : π.fixed e) : (ℓ ∘ₗ (π.fixed e).subtype) x ∈ LinearMap.range (mapIncl (τ.fixed e) (τ'.fixed e)) := by
    rw [← leviFixed_eq, mem_leviFixed]
    exact fun a ha b hb => (j _ a b x (blocks_bd h a b)).symm.trans (congrArg ℓ (x.2 _ (bd_mem_grp.2 ⟨ha, hb⟩)))
  have r := LinearMap.codRestrictOfInjective_comp_apply _ _ (incl_inj τ τ') a
  refine ⟨_, ⟨j, r⟩, fun w => ?_⟩
  obtain ⟨x, hx⟩ := j.surjective h0 (mapIncl _ _ w)
  obtain ⟨y, hy, d⟩ := JacquetExponents.jacquet (x := x) e (JacquetInducedEmbedding.eigenmap_of_jacquet L j) fun g hg => by
    obtain ⟨a, b, rfl⟩ := exists_bd h hg.2
    rw [j _ a b x (blocks_bd h a b), hx]
    exact (mem_leviFixed τ τ').1 (leviFixed_eq τ τ' e ▸ LinearMap.mem_range_self _ w) a (bd_mem_grp.1 hg.1).1 b (bd_mem_grp.1 hg.1).2
  exact ⟨⟨y, hy⟩, incl_inj τ τ' ((r _).trans (d.trans hx))⟩
end

variable (L) in
theorem exists_lift (h : m + m' = n) {X₁ : FixedVectorOperatorFamily m e} {X₂ : FixedVectorOperatorFamily m' e} (a₁ : Hecke X₁) (a₂ : Hecke X₂) : ∃ B N, Hecke B ∧ Lift h B (X₁ * Top m e L m ^ N) X₂ := by
  obtain ⟨ν₁, c₁⟩ := a₁
  obtain ⟨ν₂, c₂⟩ := a₂
  have ev (g : GLv v n) (hg : g ∈ diagBlocks m) : ∀ᶠ N : ℕ in atTop, ∀ u ∈ e.grp n ∩ lower m, (g * blockScalarDiagonal m L.ϖ ^ N)⁻¹ * u * (g * blockScalarDiagonal m L.ϖ ^ N) ∈ e.grp n :=
    (contract_lower (k := m) (norm_unif_lt L.unif) e (((e.isCompact n).inter_right isClosed_lower).image (f := fun u => g⁻¹ * u * g⁻¹⁻¹) (by fun_prop))
      (by rintro _ ⟨u, hu, rfl⟩; exact lower_conj (inv_mem (mem_diagBlocks.1 hg).2) hu.2)).mono fun N hN u hu => by simpa [mul_assoc] using hN _ ⟨u, hu, rfl⟩
  obtain ⟨N, hN⟩ := ((ν₁.support ×ˢ ν₂.support).eventually_all.2 fun p _ => ev (bd h p) (bd_mem_diagBlocks h p.1 p.2)).exists
  refine ⟨_, N, hecke_avg (∑ p ∈ ν₁.support ×ˢ ν₂.support, .single (bd h p * blockScalarDiagonal m L.ϖ ^ N) (half v n m ^ N * ν₁ p.1 * ν₂ p.2 / sqrtDelta p.1 p.2)), fun π τ τ' ℓ ℓ' r x => incl_inj τ τ' ?_⟩
  rw [r.2]
  refine apply_mean_const π.smooth (e.compact n) ℓ fun κ hκ => ?_
  obtain ⟨u, hu, y, hy, u', hu', rfl⟩ := (s_operators L).split n m e κ hκ
  obtain ⟨a, b, rfl⟩ := exists_bd h hy.2
  generalize hz : (_ ∘ₗ (π.fixed e).subtype : _ →ₗ[ℂ] π.V) x = z
  rw [LinearMap.comp_apply, comb_sum, LinearMap.sum_apply] at hz
  simp only [comb_single, LinearMap.smul_apply, Submodule.subtype_apply] at hz
  have f : Fixed π.ρ (e.grp n ∩ lower m) z := hz ▸ (fixedBy π.ρ _).sum_mem fun p hp => (fixedBy π.ρ _).smul_mem _ (Fixed.move x.2 (hN p hp))
  have E := JacquetInducedEmbedding.eigenmap_of_jacquet L r.1
  have v : ℓ z = mapIncl _ _ (TensorProduct.map ((X₁ * Top m e L m ^ N) τ.toAdm) (X₂ τ'.toAdm) (ℓ' x)) := by
    have s (p : GLv v m × GLv v m') : ℓ (π.ρ (bd h p * blockScalarDiagonal m L.ϖ ^ N) x) = levi τ τ' p.1 p.2 ((τ.central L.ϖ / half v n m) ^ N • mapIncl _ _ (ℓ' x)) := by
      rw [rep_mul, r.1 _ _ _ _ (blocks_bd h p.1 p.2), JacquetExponents.apply_pow E, r.2]
    simp only [← hz, map_sum, map_smul, s, Pi.mul_apply, Pi.pow_apply, top_self]
    generalize ℓ' x = w
    induction w with
    | add w w' a b => simp only [map_add, smul_add, Finset.sum_add_distrib, a, b]
    | tmul w w' =>
      simp only [mapIncl, TensorProduct.map_tmul, levi_tmul, Submodule.subtype_apply, smul_pow, one_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul,
        Submodule.coe_smul, c₁, c₂, comb_apply, Finsupp.sum, Finset.smul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, smul_smul, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      have := sqrtDelta_ne_zero a b
      have := half_ne_zero (v := v) (n := n) (k := m)
      congr 1; rw [div_pow]; field_simp
  rw [rep_mul, f u' hu', rep_mul, (E.2 _).1 u hu.2, r.1 _ _ _ _ (blocks_bd h a b), v]
  exact (mem_leviFixed τ τ').1 (leviFixed_eq τ τ' e ▸ LinearMap.mem_range_self _ _) a (bd_mem_grp.1 hy.1).1 b (bd_mem_grp.1 hy.1).2

end GeneralLinearForms.LocalBijection.MackeyLc
