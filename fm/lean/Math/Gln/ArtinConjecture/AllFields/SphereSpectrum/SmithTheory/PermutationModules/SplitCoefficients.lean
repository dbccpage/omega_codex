import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.PermutationModules.FreeCoefficients
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.PermutationModules.Chains
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
open Ch ArtinAllFields.Cx Topology Function
variable {p N : ℕ} [Fact p.Prime] {K L R G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G} {θ₀ : Torus N K →* Equiv.Perm Q₀}
  {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n : Equiv.Perm Q} {χ : Torus N L →* Rˣ} {χ₀ : Torus N K →* Rˣ} {f : GA L N → Q → R}
  {A : Set (Pos L)} {A₀ : Set (Pos K)}

theorem plain {W : Type} [AddCommGroup W] [Module R W] {U} {π : Submodule R (GA L N → W)} (hA : A = ∅ ∨ A = .univ) :
    Plain (Y.sys (coef S U π) A) (coef S U π) {v | v.g = 1} fun s => A = ∅ ∧ (tits L N).bd s := by
  refine ⟨BorelIwasawa.valid_sys Y, fun _ => rfl, fun s f => ?_, fun v => ⟨v.g⁻¹, inv_mul_cancel v.g, fun γ (e : γ * v.g = 1) => eq_inv_of_mul_eq_one_left e⟩⟩
  have (a : GA L N) : a ∈ Y.alive A s ↔ ¬(A = ∅ ∧ (tits L N).bd s) := by
    rcases hA with rfl | rfl <;> simp [Side.alive, Side.Allows, tits]
    exact forall_congr' fun F => by tauto
  simp only [Side.sys_null, mem_vanish, this, or_iff_not_imp_left, funext_iff]
  exact forall_comm

theorem Plain.projective {Γ I M : Type} [Group Γ] [AddCommGroup M] [Module R M] {Φ : Sys R Γ I M} {𝒮 B bd} (h : Plain Φ 𝒮 B bd)
    (pr : Module.Projective R 𝒮) : Module.Projective R Φ.Ch := h.valid.projective fun s _ => by
  by_cases b : bd s
  · have : Subsingleton (Φ.Stalk s) := Submodule.Quotient.subsingleton_iff.2 (by ext; simp [h.null, b])
    infer_instance
  · rw [← h.sub s] at pr
    exact .of_equiv (Submodule.quotEquivOfEqBot _ (by ext; simp [h.null, b])).symm

theorem mul_mem [Finite Q] (lev : IsLev p S) (sm : Smooth S θ) (hf : f ∈ inducedCoefficientModule Y S θ χ) {φ : Space Y S θ → R}
    (lc : ∀ z ∈ supp Y S θ f, ∀ᶠ y in 𝓝 z, φ y = φ z) : (fun a q => φ (.mk Y S θ a q) * f a q) ∈ inducedCoefficientModule Y S θ χ := by
  obtain ⟨c, o⟩ := isCompact_supp lev sm hf
  have := InducedSpace₂.separated Y sm
  have l : IsLocallyConstant ((supp Y S θ f).indicator φ) := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    by_cases hz : z ∈ supp Y S θ f
    · filter_upwards [lc z hz, o.mem_nhds hz] with y a b; simp [a, b, hz]
    · filter_upwards [c.isClosed.compl_mem_nhds hz] with y (a : y ∉ _); simp [a, hz]
  convert locallyConstant_mul_mem_inducedCoefficientModule lev sm l hf using 1
  funext a q
  by_cases z : f a q = 0
  · simp [z]
  · rw [Set.indicator_of_mem ((mk_mem_supp hf a q).2 z)]

variable (h : IsFix X T Y S i σ θ₀ θ m n) (res : IsRes T S i σ χ₀ χ)

theorem torus_inv (σ : G) (t : Torus N L) : ideleMap (gal L σ) ∘ ideleMap (gal L σ⁻¹) ∘ t = t := funext fun k => Units.ext <| by
  change ((finiteAdeleEmbeddingMap _).comp (finiteAdeleEmbeddingMap _)) (t k).val = _
  rw [← finiteAdeleEmbeddingMap_comp, ← gal_mul, mul_inv_cancel, gal_one, finiteAdeleEmbeddingMap_id]; rfl

include h in
theorem over_inv : IsOver Y S θ Y S θ (gal L σ⁻¹) n.symm :=
  ⟨h.layer.up.side _, h.layer.up.stable _, fun t q => by rw [Equiv.symm_apply_eq, h.gal.eqv, torus_inv, Equiv.apply_symm_apply]⟩

def galoisCoefficientEnd : Module.End R (inducedCoefficientModule Y S θ χ) :=
  (pullFn 1 (gal L σ⁻¹) n.symm).restrict fun _ => pull_mem (over_inv h) (fun t => by rw [← res.gal, torus_inv]) 1

def restrictInducedCoefficients : inducedCoefficientModule Y S θ χ →ₗ[R] inducedCoefficientModule X T θ₀ χ₀ := (pullFn 1 i m).restrict fun _ => pull_mem h.emb res.res 1

theorem galoisCoefficientEnd_apply (f a q) : (galoisCoefficientEnd h res f).1 a q = f.1 (adelicGeneralLinearMap (gal L σ⁻¹) a) (n.symm q) := congrArg (f.1 · _) (one_mul _)
theorem restrictInducedCoefficients_apply (f a q) : (restrictInducedCoefficients h res f).1 a q = f.1 (adelicGeneralLinearMap i a) (m q) := congrArg (f.1 · _) (one_mul _)

theorem coe_galoisCoefficientEnd (f) : (galoisCoefficientEnd h res f).1 = galFn σ (· ∘ n.symm) f.1 := funext₂ (galoisCoefficientEnd_apply h res f)

theorem galoisCoefficientEnd_pow_apply (k : ℕ) (f a q) : ((galoisCoefficientEnd h res ^ k) f).1 a q = f.1 (adelicGeneralLinearMap (gal L (σ⁻¹ ^ k)) a) ((n⁻¹ ^ k) q) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, galoisCoefficientEnd_apply, pow_succ', pow_succ', gal_mul, adelicGeneralLinearMap_comp]; rfl

theorem isSplit_coef (char : (p : R) = 0) : IsSplit p (galoisCoefficientEnd h res) (restrictInducedCoefficients h res) := by
  have := h.finite
  have := Finite.of_injective m h.inj
  have := InducedSpace₂.separated Y h.smooth
  have := InducedSpace₂.second Y h.smooth
  have := free_coef X h.layer.lev h.smooth₀ (smooth_res res)
  have ord : σ ^ p = 1 := h.layer.order ▸ pow_orderOf_eq_one σ
  let τ (y : Space Y S θ) := y.map Y S θ 1 (gal L σ⁻¹) n.symm
  have τ₁ (a q) : τ (.mk Y S θ a q) = .mk Y S θ (adelicGeneralLinearMap (gal L σ⁻¹) a) (n.symm q) := ((over_inv h).map_mk 1 a q).trans (by rw [one_mul])
  have τk (k : ℕ) (a q) : τ^[k] (.mk Y S θ a q) = .mk Y S θ (adelicGeneralLinearMap (gal L (σ⁻¹ ^ k)) a) ((n⁻¹ ^ k) q) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, τ₁, pow_succ', pow_succ', gal_mul, adelicGeneralLinearMap_comp]; rfl
  obtain ⟨φ, hφ⟩ := exists_open_domain (p := p) R (τ := τ) (fun z => by
    obtain ⟨a, q, rfl⟩ := z.mk_surjective
    exact (τk p a q).trans (by simp [ord, h.pow])) ((over_inv h).continuous 1)
  have moved (f : inducedCoefficientModule Y S θ χ) (hf : restrictInducedCoefficients h res f = 0) (z) (hz : z ∈ supp Y S θ f.1) : τ z ≠ z := fun e => by
    obtain ⟨y, rfl⟩ := (h.range z).2 (by
      obtain ⟨a, q, rfl⟩ := z.mk_surjective
      conv_lhs => rw [← e, τ₁, h.gal.map_mk, ← adelicGeneralLinearMap_comp, ← gal_mul]
      simp)
    obtain ⟨a, q, rfl⟩ := y.mk_surjective
    rw [h.emb.map_mk, mk_mem_supp f.2] at hz
    exact hz (congrFun₂ (congrArg Subtype.val hf) a q)
  obtain ⟨v, hv⟩ : ∃ v : (restrictInducedCoefficients h res).ker →ₗ[R] inducedCoefficientModule Y S θ χ, ∀ f a q, (v f).1 a q = φ (.mk Y S θ a q) * f.1.1 a q :=
    ⟨⟨⟨fun f => ⟨_, mul_mem h.layer.up.toIsLev h.smooth f.1.2 fun z hz => (hφ z (moved f f.2 z hz)).2⟩,
      fun _ _ => Subtype.ext (funext₂ fun _ _ => mul_add _ _ _)⟩, fun _ _ => Subtype.ext (funext₂ fun _ _ => mul_left_comm _ _ _)⟩, fun _ _ _ => rfl⟩
  refine isSplit_of char ?_ (fun f => ?_) (fun f => ?_) v (fun f => ?_) fun f y hf hy => ?_
  · ext f a q; simp [galoisCoefficientEnd_pow_apply, ord, h.pow]
  · have e : (gal L σ⁻¹).comp i = i := RingHom.ext fun x => (h.layer.fixed.range _).1 ⟨x, rfl⟩ ⟨σ⁻¹, inv_mem (Subgroup.mem_zpowers σ)⟩
    ext a q
    rw [restrictInducedCoefficients_apply, restrictInducedCoefficients_apply, galoisCoefficientEnd_apply, ← adelicGeneralLinearMap_comp, e, n.symm_apply_eq.2 ((h.fixed _).1 ⟨q, rfl⟩).symm]
  · obtain ⟨g, hg, e⟩ := exists_pull h res f.2
    exact ⟨⟨g, hg⟩, Subtype.ext e⟩
  · ext a q
    rw [restrictInducedCoefficients_apply, hv, ← restrictInducedCoefficients_apply h res, LinearMap.mem_ker.1 f.2]; exact mul_zero _
  · ext a q
    have (k) (hk : k ∈ Finset.range p) : ((galoisCoefficientEnd h res ^ k) (v (y (p - k)))).1 a q = φ (τ^[k] (.mk Y S θ a q)) * f.1 a q := by
      rw [galoisCoefficientEnd_pow_apply, hv, hy, galoisCoefficientEnd_pow_apply, τk, ← adelicGeneralLinearMap_comp, ← gal_mul, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add,
        Nat.sub_add_cancel (Finset.mem_range.1 hk).le]
      simp [ord, h.pow]
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_congr rfl this, ← Finset.sum_mul]
    by_cases z : f.1 a q = 0
    · rw [z, mul_zero]
    · rw [(hφ _ (moved f hf _ ⟨a, q, rfl, z⟩)).1, one_mul]

include h in
theorem iterate_vertexEmbeddingMap : (vertexEmbeddingMap (N := N) (gal L σ))^[p] = id := funext fun v => by
  have (k : ℕ) : (vertexEmbeddingMap (gal L σ))^[k] v = vertexEmbeddingMap (gal L (σ ^ k)) v := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, pow_succ', gal_mul, vertexEmbeddingMap_comp]
  simp [this, ← h.layer.order]

theorem setup (hA : A = ∅ ∧ A₀ = ∅ ∨ A = .univ ∧ A₀ = .univ) :
    Setup (Y.sys (inducedCoefficientModule Y S θ χ) A) (X.sys (inducedCoefficientModule X T θ₀ χ₀) A₀) {v | v.g = 1} (fun s => A = ∅ ∧ (tits L N).bd s) (vertexEmbeddingMap (gal L σ)) (vertexEmbeddingMap i)
      (galFn σ (· ∘ n.symm)) (pullFn 1 i m) (galoisCoefficientEnd h res) (restrictInducedCoefficients h res) := by
  have up : Plain (Y.sys (inducedCoefficientModule Y S θ χ) A) _ _ _ := plain (hA.imp And.left And.left)
  refine ⟨up, ?_, ⟨generalLinearEmbeddingMap (gal L σ), vertexEmbeddingMap_smul _, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ f _ => ?_,
    fun _ _ f hf => coe_galoisCoefficientEnd h res ⟨f, hf⟩ ▸ (galoisCoefficientEnd h res _).2, fun s _ f _ => ?_⟩, fun v (e : v.g = 1) => (congrArg (generalLinearEmbeddingMap (gal L σ)) e).trans (map_one _),
    vertexEmbeddingMap_injective i, fun x => ?_, fun γ => ⟨generalLinearEmbeddingMap i γ, funext (vertexEmbeddingMap_smul i γ), fun f => ?_⟩, coe_galoisCoefficientEnd h res, fun _ => rfl⟩
  · have a : vertexEmbeddingMap (N := N) i ⁻¹' {v | v.g = 1} = {v | v.g = 1} := Set.ext fun v =>
      map_eq_one_iff (generalLinearEmbeddingMap i) (Units.map_injective (Matrix.map_injective i.injective))
    have b : A = ∅ ↔ A₀ = ∅ := by rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp only [a, b, bd_vertexEmbeddingMap]
    exact plain (hA.imp And.right And.right)
  · funext a
    simp only [galFn, Side.sys_ρ, map_mul, map_inv, ← adelicGeneralLinearMap_emb (h.layer.up.side σ), ← adelicGeneralLinearMap_comp, ← gal_mul, inv_mul_cancel, gal_one, adelicGeneralLinearMap_id]
  · rw [up.null, up.null, bd_vertexEmbeddingMap]
    exact Or.imp_right (by rintro rfl; rfl)
  · rw [h.layer.fixed.bx]
    refine ⟨fun e => e ⟨σ, Subgroup.mem_zpowers σ⟩, fun e ⟨g, hg⟩ => ?_⟩
    let _ : MulAction G (SubspaceFlagVertex L N) :=
      { smul g := vertexEmbeddingMap (gal L g), one_smul v := show vertexEmbeddingMap _ v = v by simp, mul_smul a b v := show vertexEmbeddingMap _ v = vertexEmbeddingMap _ (vertexEmbeddingMap _ v) by rw [gal_mul, vertexEmbeddingMap_comp] }
    exact (Subgroup.zpowers_le (g := σ) (H := MulAction.stabilizer G x)).2 e hg
  · funext a q
    simp only [Side.sys_ρ, pullFn_apply, one_mul, map_mul, map_inv, adelicGeneralLinearMap_emb h.emb.side]

theorem isMap_quot {W : Type} [AddCommGroup W] [Module R W] {𝒮 : Submodule R (GA L N → W)} : (Y.sys 𝒮 .univ).IsMap (Y.sys 𝒮 A) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m,
    fun _ _ _ _ z a _ => z a fun _ _ => .inr (.inr trivial)⟩

theorem isMap_one {G W : Type} [Group G] [AddCommGroup W] [Module R W] {𝒮 : Submodule R (GA L N → W)} : (Y.sys 𝒮 .univ).IsMap (srcSys G Y 𝒮) id (·, 1) id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m,
    fun _ _ _ _ z => funext fun a => z a fun _ _ => .inr (.inr trivial)⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
