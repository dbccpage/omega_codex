import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Statement
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.ShortComplexDuality
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace DoubleCosetFunctionExtension
variable {S T Γ₀ 𝒢₀ Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ₀] [Group 𝒢₀] [Group Γ] [Group 𝒢]
structure GrpHyp (ι₀ : Γ₀ →* 𝒢₀) (ι : Γ →* 𝒢) (e : Γ₀ →* Γ) (ε : 𝒢₀ →* 𝒢) (K : Subgroup 𝒢) : Prop where
  normal : ε.range.Normal
  compat : ∀ γ, ι (e γ) = ε (ι₀ γ)
  stable : ∀ γ, ∀ k ∈ K, ι γ * k ∈ ε.range → γ ∈ e.range
def DoubleCosetSet₄ (ι : Γ →* 𝒢) (ε : 𝒢₀ →* 𝒢) (K : Subgroup 𝒢) : Set 𝒢 :=
  {g | ∃ γ x, ∃ k ∈ K, g = (ι γ)⁻¹ * ε x * k}
variable {ι₀ : Γ₀ →* 𝒢₀} {ι : Γ →* 𝒢} {e : Γ₀ →* Γ} {ε : 𝒢₀ →* 𝒢} {K : Subgroup 𝒢}
theorem well (H : GrpHyp ι₀ ι e ε K) {φ : Γ → 𝒢₀ → S}
    (hK : ∀ γ g, ∀ k ∈ K.comap ε, φ γ (g * k) = φ γ g)
    (hE : ∀ h γ g, φ (e h * γ) g = φ γ ((ι₀ h)⁻¹ * g))
    {γ γ' : Γ} {x x' : 𝒢₀} {k k' : 𝒢} (hk : k ∈ K) (hk' : k' ∈ K)
    (h : (ι γ)⁻¹ * ε x * k = (ι γ')⁻¹ * ε x' * k') : φ γ x = φ γ' x' := by
  have h0 : ι γ' * ((ι γ)⁻¹ * ε x * k) = ε x' * k' := by rw [h]; group
  obtain ⟨c, hcdef⟩ : ∃ c, c = k' * k⁻¹ := ⟨_, rfl⟩
  have hc : c ∈ K := hcdef ▸ K.mul_mem hk' (K.inv_mem hk)
  have hδ : ι (γ' * γ⁻¹) = ε x' * c * (ε x)⁻¹ := by
    rw [map_mul, map_inv, hcdef]
    calc _ = (ι γ' * ((ι γ)⁻¹ * ε x * k)) * k⁻¹ * (ε x)⁻¹ := by group
      _ = _ := by rw [h0]; group
  have hr : ι (γ' * γ⁻¹) * c⁻¹ ∈ ε.range := by
    rw [hδ]
    have h1 : c * (ε x)⁻¹ * c⁻¹ ∈ ε.range := H.normal.conj_mem _ (inv_mem ⟨x, rfl⟩) c
    have h2 : ε x' * c * (ε x)⁻¹ * c⁻¹ = ε x' * (c * (ε x)⁻¹ * c⁻¹) := by group
    rw [h2]; exact mul_mem ⟨x', rfl⟩ h1
  obtain ⟨y, hy⟩ := H.stable _ _ (K.inv_mem hc) hr
  have hγ : γ' = e y * γ := by rw [hy]; group
  have h3 : (ι₀ y)⁻¹ * x' = x * (x⁻¹ * (ι₀ y)⁻¹ * x') := by group
  have h4 : ε (x⁻¹ * (ι₀ y)⁻¹ * x') = c⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_inv, ← H.compat y, hy, hδ]; group
  rw [hγ, hE, h3, hK _ _ _ (by rw [Subgroup.mem_comap, h4]; exact K.inv_mem hc)]
open Classical in
def extFn (ι : Γ →* 𝒢) (ε : 𝒢₀ →* 𝒢) (K : Subgroup 𝒢) (φ : Γ → 𝒢₀ → S) (g : 𝒢) : S :=
  if h : g ∈ DoubleCosetSet₄ ι ε K then φ h.choose h.choose_spec.choose else 0
theorem extFn_eq (H : GrpHyp ι₀ ι e ε K) {φ : Γ → 𝒢₀ → S}
    (hK : ∀ γ g, ∀ k ∈ K.comap ε, φ γ (g * k) = φ γ g)
    (hE : ∀ h γ g, φ (e h * γ) g = φ γ ((ι₀ h)⁻¹ * g)) (γ : Γ) (x : 𝒢₀) {k : 𝒢} (hk : k ∈ K) :
    extFn ι ε K φ ((ι γ)⁻¹ * ε x * k) = φ γ x := by
  have hz : (ι γ)⁻¹ * ε x * k ∈ DoubleCosetSet₄ ι ε K := ⟨γ, x, k, hk, rfl⟩
  rw [extFn, dif_pos hz]
  obtain ⟨k', hk', h⟩ := hz.choose_spec.choose_spec
  exact well H hK hE hk' hk h.symm
theorem extFn_off {φ : Γ → 𝒢₀ → S} {g : 𝒢} (h : g ∉ DoubleCosetSet₄ ι ε K) : extFn ι ε K φ g = 0 := by
  rw [extFn, dif_neg h]
theorem mem_zset_of_mul_right_mem {g k : 𝒢} (hk : k ∈ K) (h : g * k ∈ DoubleCosetSet₄ ι ε K) : g ∈ DoubleCosetSet₄ ι ε K := by
  obtain ⟨γ, x, k', hk', h⟩ := h
  exact ⟨γ, x, k' * k⁻¹, K.mul_mem hk' (K.inv_mem hk), by rw [← mul_assoc, ← h]; group⟩
theorem mem_zset_of_inv_mul_mem {g : 𝒢} (δ : Γ) (h : (ι δ)⁻¹ * g ∈ DoubleCosetSet₄ ι ε K) : g ∈ DoubleCosetSet₄ ι ε K := by
  obtain ⟨γ, x, k, hk, h⟩ := h
  refine ⟨γ * δ⁻¹, x, k, hk, ?_⟩
  have : g = ι δ * ((ι δ)⁻¹ * g) := by group
  rw [this, h, map_mul, map_inv]; group
theorem mem_zset_of_mul_range_mem (H : GrpHyp ι₀ ι e ε K) {g : 𝒢} (y : 𝒢₀) (h : g * ε y ∈ DoubleCosetSet₄ ι ε K) : g ∈ DoubleCosetSet₄ ι ε K := by
  obtain ⟨γ, x, k, hk, h⟩ := h
  obtain ⟨z, hz⟩ : k * (ε y)⁻¹ * k⁻¹ ∈ ε.range := H.normal.conj_mem _ (inv_mem ⟨y, rfl⟩) k
  refine ⟨γ, x * z, k, hk, ?_⟩
  have : g = (g * ε y) * (ε y)⁻¹ := by group
  rw [this, h, map_mul, hz]; group
theorem transl_map (u : MonoidAlgebra S 𝒢₀) (f : 𝒢 → S) (x : 𝒢) (g : 𝒢₀) :
    transl S (MonoidAlgebra.mapDomain ε u) f (x * ε g) = transl S u (fun y => f (x * ε y)) g := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c => simp [MonoidAlgebra.mapDomain_single, transl_single, mul_assoc]
theorem transl_off (u : MonoidAlgebra S 𝒢₀) (f : 𝒢 → S) (g : 𝒢) (h : ∀ y, f (g * ε y) = 0) :
    transl S (MonoidAlgebra.mapDomain ε u) f g = 0 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single y c => simp [MonoidAlgebra.mapDomain_single, transl_single, h]
theorem inv_val {a : (Level.triv S K).Act T} (f : Fn a S) {k : 𝒢} (hk : k ∈ K) (g : 𝒢) :
    f.val (g * k) = f.val g :=
  (f.2 ⟨k, hk⟩ g).trans (one_smul S (f.val g))
theorem triv_fix {k : (Level.triv S K).K} {u v : S} (h : u = v) : u = ((Level.triv S K).χ k).val • v :=
  h.trans (one_smul S v).symm
variable {a₀ : (Level.triv S (K.comap ε)).Act T} {a : (Level.triv S K).Act T}
def down (ι : Γ →* 𝒢) (ε : 𝒢₀ →* 𝒢) (a₀ : (Level.triv S (K.comap ε)).Act T) (f : Fn a S) (γ : Γ) : Fn a₀ S :=
  ⟨fun g => f.val ((ι γ)⁻¹ * ε g), fun k g => triv_fix (by
    have := inv_val f (show ε k.1 ∈ K from k.2) ((ι γ)⁻¹ * ε g)
    rwa [mul_assoc, ← map_mul] at this)⟩
theorem down_val (f : Fn a S) (γ : Γ) (g : 𝒢₀) : (down ι ε a₀ f γ).val g = f.val ((ι γ)⁻¹ * ε g) := rfl
theorem down_smul (hop : ∀ s, a.op s = MonoidAlgebra.mapDomain ε (a₀.op s)) (t : T) (f : Fn a S) (γ : Γ) :
    down ι ε a₀ (t • f) γ = t • down ι ε a₀ f γ := Fn.ext fun g => by
  show transl S (a.op t) f.val _ = transl S (a₀.op t) (fun y => f.val ((ι γ)⁻¹ * ε y)) g
  rw [hop, transl_map]
def IsEq (ι₀ : Γ₀ →* 𝒢₀) (e : Γ₀ →* Γ) (φ : Γ → Fn a₀ S) : Prop :=
  ∀ h γ g, (φ (e h * γ)).val g = (φ γ).val ((ι₀ h)⁻¹ * g)
theorem isEq_down (H : GrpHyp ι₀ ι e ε K) (f : Fn a S) : IsEq ι₀ e (down ι ε a₀ f) := fun h γ g => by
  simp only [down_val, map_mul, mul_inv_rev, H.compat, map_inv, mul_assoc]
def extUp (H : GrpHyp ι₀ ι e ε K) (a : (Level.triv S K).Act T) (φ : Γ → Fn a₀ S) (hφ : IsEq ι₀ e φ) : Fn a S :=
  ⟨extFn ι ε K fun γ => (φ γ).val, fun k g => triv_fix (by
    have hk : k.1 ∈ K := k.2
    have hK : ∀ γ g, ∀ k ∈ K.comap ε, (φ γ).val (g * k) = (φ γ).val g := fun γ g k hk => inv_val (φ γ) hk g
    by_cases hg : g ∈ DoubleCosetSet₄ ι ε K
    · obtain ⟨γ, x, k', hk', rfl⟩ := hg
      rw [extFn_eq H hK hφ γ x hk', mul_assoc, extFn_eq H hK hφ γ x (K.mul_mem hk' hk)]
    · rw [extFn_off hg, extFn_off fun h => hg (mem_zset_of_mul_right_mem hk h)])⟩
theorem extUp_val (H : GrpHyp ι₀ ι e ε K) (φ : Γ → Fn a₀ S) (hφ : IsEq ι₀ e φ) (γ : Γ) (x : 𝒢₀) {k : 𝒢} (hk : k ∈ K) :
    (extUp H a φ hφ).val ((ι γ)⁻¹ * ε x * k) = (φ γ).val x :=
  extFn_eq H (fun γ g k hk => inv_val (φ γ) hk g) hφ γ x hk
theorem extUp_off (H : GrpHyp ι₀ ι e ε K) (φ : Γ → Fn a₀ S) (hφ : IsEq ι₀ e φ) {g : 𝒢} (h : g ∉ DoubleCosetSet₄ ι ε K) :
    (extUp H a φ hφ).val g = 0 := extFn_off (φ := fun γ => (φ γ).val) h
theorem down_extUp (H : GrpHyp ι₀ ι e ε K) (φ : Γ → Fn a₀ S) (hφ : IsEq ι₀ e φ) (γ : Γ) :
    down ι ε a₀ (extUp H a φ hφ) γ = φ γ := Fn.ext fun g => by
  have := extUp_val (a := a) H φ hφ γ g K.one_mem
  rwa [mul_one] at this
theorem fn_ext {f f' : Fn a S} (h : ∀ γ x, f.val ((ι γ)⁻¹ * ε x) = f'.val ((ι γ)⁻¹ * ε x))
    (h' : ∀ g, g ∉ DoubleCosetSet₄ ι ε K → f.val g = f'.val g) : f = f' := Fn.ext fun g => by
  by_cases hg : g ∈ DoubleCosetSet₄ ι ε K
  · obtain ⟨γ, x, k, hk, rfl⟩ := hg
    rw [inv_val f hk, inv_val f' hk, h]
  · exact h' g hg
theorem extUp_add (H : GrpHyp ι₀ ι e ε K) {φ ψ χ : Γ → Fn a₀ S} (hφ : IsEq ι₀ e φ) (hψ : IsEq ι₀ e ψ)
    (hχ : IsEq ι₀ e χ) (h : ∀ γ, χ γ = φ γ + ψ γ) : extUp H a χ hχ = extUp H a φ hφ + extUp H a ψ hψ := by
  refine fn_ext (ι := ι) (ε := ε) (fun γ x => ?_) fun g hg => ?_
  · have e₁ := extUp_val (a := a) H χ hχ γ x K.one_mem
    have e₂ := extUp_val (a := a) H φ hφ γ x K.one_mem
    have e₃ := extUp_val (a := a) H ψ hψ γ x K.one_mem
    rw [mul_one] at e₁ e₂ e₃
    show _ = (extUp H a φ hφ).val _ + (extUp H a ψ hψ).val _
    rw [e₁, e₂, e₃, h]; rfl
  · show _ = (extUp H a φ hφ).val _ + (extUp H a ψ hψ).val _
    rw [extUp_off H _ _ hg, extUp_off H _ _ hg, extUp_off H _ _ hg, add_zero]
theorem extUp_smul (H : GrpHyp ι₀ ι e ε K) (hop : ∀ s, a.op s = MonoidAlgebra.mapDomain ε (a₀.op s)) (t : T)
    {φ χ : Γ → Fn a₀ S} (hφ : IsEq ι₀ e φ) (hχ : IsEq ι₀ e χ) (h : ∀ γ, χ γ = t • φ γ) :
    extUp H a χ hχ = t • extUp H a φ hφ := by
  refine fn_ext (ι := ι) (ε := ε) (fun γ x => ?_) fun g hg => ?_
  · have e₁ := extUp_val (a := a) H χ hχ γ x K.one_mem
    rw [mul_one] at e₁
    rw [e₁, h, ← down_extUp (a := a) H φ hφ γ, ← down_smul hop]; rfl
  · rw [extUp_off H _ _ hg]
    show _ = transl S (a.op t) (extUp H a φ hφ).val g
    rw [hop, transl_off]
    exact fun y => extUp_off H _ _ fun h => hg (mem_zset_of_mul_range_mem H y h)
theorem extUp_rho (H : GrpHyp ι₀ ι e ε K) (δ : Γ) {φ χ : Γ → Fn a₀ S} (hφ : IsEq ι₀ e φ) (hχ : IsEq ι₀ e χ)
    (h : ∀ γ, χ γ = φ (γ * δ)) : extUp H a χ hχ = Fn.rho a S ι δ (extUp H a φ hφ) := by
  refine fn_ext (ι := ι) (ε := ε) (fun γ x => ?_) fun g hg => ?_
  · have e₁ := extUp_val (a := a) H χ hχ γ x K.one_mem
    have e₂ := extUp_val (a := a) H φ hφ (γ * δ) x K.one_mem
    rw [mul_one] at e₁ e₂
    show _ = (extUp H a φ hφ).val ((ι δ)⁻¹ * ((ι γ)⁻¹ * ε x))
    rw [e₁, h, ← e₂, map_mul, mul_inv_rev, mul_assoc]
  · show _ = (extUp H a φ hφ).val ((ι δ)⁻¹ * g)
    rw [extUp_off H _ _ hg, extUp_off H _ _ fun h => hg (mem_zset_of_inv_mul_mem δ h)]
end DoubleCosetFunctionExtension
end MiddleDegreeVanishing
end
end
section
open CategoryTheory NumberField
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
def KillsBelow {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] {L : Level S 𝒢}
    (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) (t : T) (n : ℕ) : Prop :=
  ∀ b < n, ∀ x : coh a N ι b, t • x = 0
def ActPush : Prop := ∀ (S T H 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group H] [Group 𝒢] (KH : Subgroup H)
  (a : (Level.triv S KH).Act T) (j : H →* 𝒢) (K : Subgroup 𝒢), (∀ k ∈ KH, j k ∈ K) →
  (∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (j k)⁻¹) (j h)) →
  ∃ a' : (Level.triv S K).Act T, ∀ t, a'.op t = MonoidAlgebra.mapDomain j (a.op t)
def IsMinusculeDiagonal₂ {E : Type} [Field E] [NumberField E] (w : AdelicSymplecticBasics.Pl E) (i : ℕ) (δ : GL (Fin 4) (AdelicSymplecticBasics.Fv E w)) : Prop :=
  ∃ ϖ : AdelicSymplecticBasics.Fv E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    δ.val = Matrix.diagonal fun r : Fin 4 => if r.val < i then ϖ else 1
def ActLoc : Prop := ∀ (S : Type) [CommRing S] (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (w : ι → AdelicSymplecticBasics.Pl E), ∃ a : (Level.triv S (Subgroup.pi Set.univ fun v => UnitarySimilitudeShimura.KOs (w v) 4)).Act (MvPolynomial (ι × ℕ) S),
    ∀ v i δ, i ≤ 4 → IsMinusculeDiagonal₂ (w v) i δ → a.op (MvPolynomial.X (v, i)) -
      dbl S (MonoidHom.mulSingle (fun v => GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v))) v) (UnitarySimilitudeShimura.KOs (w v) 4) δ ∈
        (Level.triv S (Subgroup.pi Set.univ fun v => UnitarySimilitudeShimura.KOs (w v) 4)).ideal
def HsLevel : Prop := ∀ (S T Γ 𝒢 : Type) [Field S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢)
  (K' K : Subgroup 𝒢) (a' : (Level.triv S K').Act T) (a : (Level.triv S K).Act T) (t : T) (n : ℕ), K' ≤ K →
  (∀ k ∈ K, ∀ x ∈ K', k * x * k⁻¹ ∈ K') → (K'.subgroupOf K).FiniteIndex → (∀ s, a.op s = a'.op s) →
  (∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : S) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈ (Level.triv S K').ideal) →
  KillsBelow a' S ι t n → KillsBelow a S ι (t ^ n) n
def SimKer : Prop := ∀ (S T Γ₀ 𝒢₀ Γ 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ₀] [Group 𝒢₀] [Group Γ]
  [Group 𝒢] (ι₀ : Γ₀ →* 𝒢₀) (ι : Γ →* 𝒢) (e : Γ₀ →* Γ) (ε : 𝒢₀ →* 𝒢) (K : Subgroup 𝒢)
  (a₀ : (Level.triv S (K.comap ε)).Act T) (a : (Level.triv S K).Act T) (t : T) (n : ℕ),
  Function.Injective e → Function.Injective ε → ε.range.Normal → (∀ γ, ι (e γ) = ε (ι₀ γ)) →
  (∀ γ, ∀ k ∈ K, ι γ * k ∈ ε.range → γ ∈ e.range) → (∀ s, a.op s = MonoidAlgebra.mapDomain ε (a₀.op s)) →
  KillsBelow a S ι t n → KillsBelow a₀ S ι₀ t n
def HeckeActionOnGroupCohomology : Prop := ∀ (S T Γ 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢)
  (K : Subgroup 𝒢) (a : (Level.triv S K).Act T) (b : ℕ),
  letI : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
  ∃ e : coh a S ι b ≃+ groupCohomology (UniformisedCohomology.funRep S Γ (𝒢 ⧸ K)) b,
    (∀ (s : S) x, e (algebraMap S T s • x) = s • e x) ∧
    ∀ (t : T) (H : Type) [Group H] (j : H →* 𝒢) (KH : Subgroup H) (δ : H) (S' : Type) [MulAction Γ S']
      (m : 𝒢 → S') (π₁ π₂ : S' →[Γ] (𝒢 ⧸ K)) (σ : UniformisedCohomology.funRep S Γ S' ⟶ UniformisedCohomology.funRep S Γ (𝒢 ⧸ K)),
      a.op t - dbl S j KH δ ∈ (Level.triv S K).ideal → (MulAction.orbit KH (δ : H ⧸ KH)).Finite →
      (∀ h, j h ∈ K ↔ h ∈ KH) → (∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (j k)⁻¹) (j h)) →
      Function.Surjective m → (∀ g g', m g = m g' ↔ g⁻¹ * g' ∈ K ∧ (j δ)⁻¹ * (g⁻¹ * g') * j δ ∈ K) →
      (∀ g, π₁ (m g) = (g * j δ : 𝒢)) → (∀ g, π₂ (m g) = (g : 𝒢)) →
      (∀ (f : S' → S) (s : 𝒢 ⧸ K), (σ.hom f : 𝒢 ⧸ K → S) s = ∑ᶠ s' ∈ π₂ ⁻¹' {s}, f s') →
      ∀ x, e (t • x) = groupCohomology.map (MonoidHom.id Γ) (UniformisedCohomology.funPull S π₁ ≫ σ) b (e x)
def SumFib : Prop := ∀ (S Γ : Type) [CommRing S] [Group Γ] (A B : Type) [MulAction Γ A] [MulAction Γ B] (π : A →[Γ] B),
  (∀ s, (π ⁻¹' {s}).Finite) → ∃ σ : UniformisedCohomology.funRep S Γ A ⟶ UniformisedCohomology.funRep S Γ B,
    ∀ (f : A → S) (s : B), (σ.hom f : B → S) s = ∑ᶠ s' ∈ π ⁻¹' {s}, f s'
def HeckeCoefficientChange : Prop := ∀ (S S' T T' Γ 𝒢 I : Type) [Field S] [Field S'] [Algebra S S'] [Module.Finite S S'] [CommRing T]
  [Algebra S T] [CommRing T'] [Algebra S' T'] [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
  (a : (Level.triv S K).Act T) (a' : (Level.triv S' K).Act T') (t : I → T) (t' : I → T') (Q : MvPolynomial I ℤ) (n : ℕ),
  (∀ i, a'.op (t' i) - MonoidAlgebra.mapRingHom 𝒢 (algebraMap S S') (a.op (t i)) ∈ (Level.triv S' K).ideal) →
  KillsBelow a S ι (MvPolynomial.aeval t Q) n → KillsBelow a' S' ι (MvPolynomial.aeval t' Q) n
end MiddleDegreeVanishing
end
end
section
open CategoryTheory
noncomputable section
namespace MiddleDegreeVanishing
namespace CochainsForgetAbelian
variable {R₁ R₂ Γ : Type} [CommRing R₁] [CommRing R₂] [Group Γ]

abbrev forgetAb (R : Type) [CommRing R] : ModuleCat.{0} R ⥤ AddCommGrpCat.{0} := forget₂ (ModuleCat R) AddCommGrpCat

abbrev cochainsAb {R : Type} [CommRing R] (M : Rep R Γ) : CochainComplex AddCommGrpCat.{0} ℕ :=
  ((forgetAb R).mapHomologicalComplex _).obj (groupCohomology.inhomogeneousCochains M)

theorem add_sign (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V →+ N.V) (m : ℕ) (x : M.V) :
    Φ ((-1 : R₁) ^ m • x) = (-1 : R₂) ^ m • Φ x := by
  rcases Nat.even_or_odd m with h | h <;> simp [h.neg_one_pow]

def cochainsAbHom (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V →+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) :
    cochainsAb M ⟶ cochainsAb N where
  f n := AddCommGrpCat.ofHom (Φ.compLeft (Fin n → Γ))
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    ext f
    funext g
    show ((groupCohomology.inhomogeneousCochains N).d i (i + 1)).hom (fun x => Φ (f x)) g =
      Φ (((groupCohomology.inhomogeneousCochains M).d i (i + 1)).hom f g)
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    have hM : (inhomogeneousCochains.d M i).hom f g = M.ρ (g 0) (f fun k => g k.succ) +
        Finset.univ.sum fun j : Fin (i + 1) =>
          (-1 : R₁) ^ ((j : ℕ) + 1) • (f : (Fin i → Γ) → M.V) (Fin.contractNth j (· * ·) g) := rfl
    have hN : (inhomogeneousCochains.d N i).hom (fun x => Φ (f x)) g = N.ρ (g 0) (Φ (f fun k => g k.succ)) +
        Finset.univ.sum fun j : Fin (i + 1) =>
          (-1 : R₂) ^ ((j : ℕ) + 1) • Φ ((f : (Fin i → Γ) → M.V) (Fin.contractNth j (· * ·) g)) := rfl
    rw [hM, hN, map_add, map_sum, hΦ]
    simp only [add_sign M N]


def cochainsAbIso (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V ≃+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) : cochainsAb M ≅ cochainsAb N where
  hom := cochainsAbHom M N Φ.toAddMonoidHom hΦ
  inv := cochainsAbHom N M Φ.symm.toAddMonoidHom fun g x => Φ.injective (by
    simp [hΦ])
  hom_inv_id := by
    ext n f
    funext g
    exact Φ.symm_apply_apply _
  inv_hom_id := by
    ext n f
    funext g
    exact Φ.apply_symm_apply _

def hIso (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V ≃+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) (n : ℕ) :
    (forgetAb R₁).obj (groupCohomology M n) ≅ (forgetAb R₂).obj (groupCohomology N n) :=
  (((groupCohomology.inhomogeneousCochains M).sc n).mapHomologyIso (forgetAb R₁)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainsAbIso M N Φ hΦ) ≪≫
    ((groupCohomology.inhomogeneousCochains N).sc n).mapHomologyIso (forgetAb R₂)

theorem smul_map {R : Type} [CommRing R] (M : Rep R Γ) (r : R) (n : ℕ) (x : groupCohomology M n) :
    groupCohomology.map (MonoidHom.id Γ) (r • 𝟙 M) n x = r • x := by
  have h : groupCohomology.cochainsMap (MonoidHom.id Γ) (r • 𝟙 M) = r • 𝟙 _ := by
    ext n f
    rfl
  have h2 : groupCohomology.map (MonoidHom.id Γ) (r • 𝟙 M) n = r • 𝟙 _ := by
    have h3 : (HomologicalComplex.shortComplexFunctor _ _ n).map
        (r • 𝟙 (groupCohomology.inhomogeneousCochains M)) = r • 𝟙 _ := by
      ext <;> rfl
    rw [groupCohomology.map, h]
    show ShortComplex.homologyMap _ = _
    rw [h3, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl
  rw [h2]
  rfl

theorem square3 {C : Type*} [Category C] {a b c d a' b' c' d' : C} {x : a ⟶ a'} {p : a' ⟶ b'} {y' : b ⟶ b'}
    {p₀ : a ⟶ b} {q : b' ⟶ c'} {q₀ : b ⟶ c} {z : c ⟶ c'} {r : c' ⟶ d'} {r₀ : c ⟶ d} {w : d ⟶ d'}
    (h1 : x ≫ p = p₀ ≫ y') (h2 : y' ≫ q = q₀ ≫ z) (h3 : z ≫ r = r₀ ≫ w) :
    x ≫ p ≫ q ≫ r = (p₀ ≫ q₀ ≫ r₀) ≫ w := by
  calc x ≫ p ≫ q ≫ r = (x ≫ p) ≫ q ≫ r := by simp
    _ = p₀ ≫ (y' ≫ q) ≫ r := by rw [h1]; simp
    _ = p₀ ≫ q₀ ≫ (z ≫ r) := by rw [h2]; simp
    _ = _ := by rw [h3]; simp

theorem hIso_nat (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V ≃+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) (n : ℕ)
    (u : M ⟶ M) (v : N ⟶ N) (huv : ∀ x, Φ (u.hom x) = v.hom (Φ x)) :
    (forgetAb R₁).map (groupCohomology.map (MonoidHom.id Γ) u n) ≫ (hIso M N Φ hΦ n).hom =
      (hIso M N Φ hΦ n).hom ≫ (forgetAb R₂).map (groupCohomology.map (MonoidHom.id Γ) v n) := by
  let U := groupCohomology.cochainsMap (MonoidHom.id Γ) u
  let V := groupCohomology.cochainsMap (MonoidHom.id Γ) v
  have sq : ((forgetAb R₁).mapHomologicalComplex _).map U ≫ (cochainsAbIso M N Φ hΦ).hom =
      (cochainsAbIso M N Φ hΦ).hom ≫ ((forgetAb R₂).mapHomologicalComplex _).map V := by
    ext k f
    funext g
    exact huv _
  have sq' := congrArg (HomologicalComplex.homologyFunctor _ _ n).map sq
  simp only [Functor.map_comp] at sq'
  have n1 := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map U) (forgetAb R₁)
  have n2 := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map V) (forgetAb R₂)
  have e1 : (forgetAb R₁).map (groupCohomology.map (MonoidHom.id Γ) u n) ≫
      (((groupCohomology.inhomogeneousCochains M).sc n).mapHomologyIso (forgetAb R₁)).inv =
      (((groupCohomology.inhomogeneousCochains M).sc n).mapHomologyIso (forgetAb R₁)).inv ≫
        (HomologicalComplex.homologyFunctor _ _ n).map (((forgetAb R₁).mapHomologicalComplex _).map U) := n1
  have e2 : (HomologicalComplex.homologyFunctor _ _ n).map (((forgetAb R₂).mapHomologicalComplex _).map V) ≫
      (((groupCohomology.inhomogeneousCochains N).sc n).mapHomologyIso (forgetAb R₂)).hom =
      (((groupCohomology.inhomogeneousCochains N).sc n).mapHomologyIso (forgetAb R₂)).hom ≫
        (forgetAb R₂).map (groupCohomology.map (MonoidHom.id Γ) v n) := n2
  exact square3 e1 sq' e2

theorem add_sq {A : ModuleCat.{0} R₁} {B : ModuleCat.{0} R₂} (i : (forgetAb R₁).obj A ≅ (forgetAb R₂).obj B) (u : A ⟶ A) (v : B ⟶ B)
    (h : (forgetAb R₁).map u ≫ i.hom = i.hom ≫ (forgetAb R₂).map v) (x : A) :
    i.addCommGroupIsoToAddEquiv (u x) = v (i.addCommGroupIsoToAddEquiv x) :=
  congrArg (fun φ => AddCommGrpCat.Hom.hom φ x) h

def cohEquiv (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V ≃+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) (n : ℕ) :
    groupCohomology M n ≃+ groupCohomology N n :=
  (hIso M N Φ hΦ n).addCommGroupIsoToAddEquiv

theorem cohEquiv_map (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V ≃+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) (n : ℕ)
    (u : M ⟶ M) (v : N ⟶ N) (huv : ∀ x, Φ (u.hom x) = v.hom (Φ x)) (x : groupCohomology M n) :
    cohEquiv M N Φ hΦ n (groupCohomology.map (MonoidHom.id Γ) u n x) =
      groupCohomology.map (MonoidHom.id Γ) v n (cohEquiv M N Φ hΦ n x) :=
  add_sq (hIso M N Φ hΦ n) _ _ (hIso_nat M N Φ hΦ n u v huv) x

end CochainsForgetAbelian
end MiddleDegreeVanishing
end
end
section
open MonoidAlgebra
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace HeckeGeneratorAction
variable {S S' G G' H I : Type} [CommRing S] [CommRing S'] [Group G] [Group G'] [Group H]

theorem gen_eq (K : Subgroup G) (k : (Level.triv S K).K) :
    single k.1 (1 : S) - single 1 (((Level.triv S K).χ k).val) = single k.1 1 - 1 := by
  have : (Level.triv S K).χ k = 1 := rfl
  rw [this, Units.val_one, MonoidAlgebra.one_def]

theorem gen_mem (K : Subgroup G) {k : G} (hk : k ∈ K) :
    single k (1 : S) - 1 ∈ (Level.triv S K).ideal := by
  have : single k (1 : S) - single 1 (((Level.triv S K).χ ⟨k, hk⟩).val) ∈ (Level.triv S K).ideal :=
    Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
  rwa [gen_eq K ⟨k, hk⟩] at this

theorem map_ideal (K : Subgroup G) (J : Ideal (MonoidAlgebra S' G')) (Φ : MonoidAlgebra S G →+* MonoidAlgebra S' G')
    (h : ∀ k ∈ K, Φ (single k 1 - 1) ∈ J) {x : MonoidAlgebra S G} (hx : x ∈ (Level.triv S K).ideal) : Φ x ∈ J := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    beta_reduce
    rw [gen_eq]
    exact h k.1 k.2
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hx

theorem push_ideal {KH : Subgroup H} {K : Subgroup G} (j : H →* G) (h1 : ∀ k ∈ KH, j k ∈ K)
    {x : MonoidAlgebra S H} (hx : x ∈ (Level.triv S KH).ideal) :
    mapDomainAlgHom S S j x ∈ (Level.triv S K).ideal :=
  map_ideal (S := S) (S' := S) KH (Level.triv S K).ideal (mapDomainAlgHom S S j).toRingHom (fun k hk => by
    have e : (mapDomainAlgHom S S j).toRingHom (single k 1 - 1) = single (j k) 1 - 1 := by
      rw [map_sub, map_one]
      simp
    rw [e]
    exact gen_mem K (h1 k hk)) hx

theorem comm_single (j : H →* G) {c : G} (hc : ∀ h, Commute c (j h)) (t : MonoidAlgebra S H) :
    single c 1 * mapDomainAlgHom S S j t = mapDomainAlgHom S S j t * single c 1 := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | single h r => simp [single_mul_single, (hc h).eq]

theorem push_mem {KH : Subgroup H} {K : Subgroup G} (j : H →* G) (h1 : ∀ k ∈ KH, j k ∈ K)
    (h2 : ∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (j k)⁻¹) (j h)) {t : MonoidAlgebra S H}
    (ht : t ∈ (Level.triv S KH).hecke) : mapDomainAlgHom S S j t ∈ (Level.triv S K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k, hk⟩, rfl⟩ := hx
    beta_reduce
    rw [gen_eq]
    obtain ⟨k0, hk0, hc⟩ := h2 k hk
    have hcK : k * (j k0)⁻¹ ∈ K := mul_mem hk (inv_mem (h1 _ hk0))
    have comm := comm_single (S := S) j hc t
    have e1 : single k (1 : S) = single (k * (j k0)⁻¹) 1 * single (j k0) 1 := by simp [single_mul_single]
    have e2 : (single k (1 : S) - 1) * mapDomainAlgHom S S j t = single (k * (j k0)⁻¹) 1 *
        mapDomainAlgHom S S j ((single k0 1 - 1) * t) + mapDomainAlgHom S S j t * (single (k * (j k0)⁻¹) 1 - 1) := by
      have hj : mapDomainAlgHom S S j (single k0 1) = single (j k0) (1 : S) := by simp
      rw [map_mul, map_sub, map_one, hj, e1]
      simp only [sub_mul, mul_sub, mul_one, one_mul, ← mul_assoc, comm]
      abel
    rw [e2]
    exact add_mem (Ideal.mul_mem_left _ _ (push_ideal j h1 (ht _ (gen_mem KH hk0))))
      (Ideal.mul_mem_left _ _ (gen_mem K hcK))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

end HeckeGeneratorAction
open HeckeGeneratorAction

theorem actPush : ActPush := by
  intro S T H 𝒢 _ _ _ _ _ KH a j K h1 h2
  refine ⟨⟨fun t => mapDomainAlgHom S S j (a.op t), fun t => push_mem j h1 h2 (a.mem t), fun s t => ?_,
    fun s t => ?_, fun s => ?_⟩, fun _ => rfl⟩
  · simpa only [map_sub, map_add] using push_ideal j h1 (a.add s t)
  · simpa only [map_sub, map_mul] using push_ideal j h1 (a.mul s t)
  · simpa only [map_sub, AlgHom.commutes] using push_ideal j h1 (a.alg s)

namespace HeckeGeneratorAction
variable {S G I : Type} [CommRing S] [Group G]
open scoped IsMulCommutative in
theorem exists_algHom {Q : Type} [Ring Q] [Algebra S Q] (d : I → Q) (hd : ∀ i j, d i * d j = d j * d i) :
    ∃ f : MvPolynomial I S →ₐ[S] Q, ∀ i, f (MvPolynomial.X i) = d i := by
  have hc : ∀ a ∈ Set.range d, ∀ b ∈ Set.range d, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hd i j
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin S hc
  let e : I → Algebra.adjoin S (Set.range d) := fun i => ⟨d i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  exact ⟨(Algebra.adjoin S (Set.range d)).val.comp (MvPolynomial.aeval e), fun i => by simp [e]⟩

def heckeCon (K : Subgroup G) : RingCon (Level.triv S K).hecke where
  r x y := x.1 - y.1 ∈ (Level.triv S K).ideal
  iseqv := ⟨fun _ => by simp, fun h => by simpa using neg_mem h,
    fun h h' => by simpa using add_mem h h'⟩
  add' {w x y z} h h' := by
    have := add_mem h h'
    rwa [sub_add_sub_comm] at this
  mul' {w x y z} h h' := by
    have e : w.1 * y.1 - x.1 * z.1 = (w.1 - x.1) * y.1 + x.1 * (y.1 - z.1) := by noncomm_ring
    show w.1 * y.1 - x.1 * z.1 ∈ _
    rw [e]
    exact add_mem (y.2 _ h) (Ideal.mul_mem_left _ _ h')

theorem act_of_comm (K : Subgroup G) (D : I → MonoidAlgebra S G) (hD : ∀ i, D i ∈ (Level.triv S K).hecke)
    (hc : ∀ i j, D i * D j - D j * D i ∈ (Level.triv S K).ideal) :
    ∃ a : (Level.triv S K).Act (MvPolynomial I S), ∀ i, a.op (MvPolynomial.X i) - D i ∈ (Level.triv S K).ideal := by
  let c := heckeCon (S := S) K
  let d : I → c.Quotient := fun i => ((⟨D i, hD i⟩ : (Level.triv S K).hecke) : c.Quotient)
  obtain ⟨f, hf⟩ := exists_algHom (S := S) d fun i j => (c.eq).2 (hc i j)
  have hs : ∀ q : c.Quotient, ∃ t : (Level.triv S K).hecke, (t : c.Quotient) = q :=
    fun q => Quotient.inductionOn' q fun t => ⟨t, rfl⟩
  choose l hl using hs
  refine ⟨⟨fun p => (l (f p)).1, fun p => (l (f p)).2, fun s t => ?_, fun s t => ?_, fun s => ?_⟩, fun i => ?_⟩
  · refine (c.eq (a := l (f (s + t))) (b := l (f s) + l (f t))).1 ?_
    rw [RingCon.coe_add, hl, hl, hl, map_add]
  · refine (c.eq (a := l (f (s * t))) (b := l (f s) * l (f t))).1 ?_
    rw [RingCon.coe_mul, hl, hl, hl, map_mul]
  · refine (c.eq (a := l (f (algebraMap S _ s))) (b := algebraMap S _ s)).1 ?_
    rw [hl, AlgHom.commutes]
    rfl
  · refine (c.eq (a := l (f (MvPolynomial.X i))) (b := ⟨D i, hD i⟩)).1 ?_
    rw [hl, hf]
end HeckeGeneratorAction
end MiddleDegreeVanishing
end
end
section
open CategoryTheory
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
theorem sumFib : SumFib := by
  intro S Γ _ _ A B _ _ π hfin
  refine ⟨Rep.ofHom ⟨{ toFun := fun f s => ∑ᶠ s' ∈ π ⁻¹' {s}, f s', map_add' := ?_, map_smul' := ?_ }, ?_⟩,
    fun f s => rfl⟩
  · intro f f'
    funext s
    exact finsum_mem_add_distrib (hfin s)
  · intro c f
    funext s
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin s), finsum_mem_eq_finite_toFinset_sum _ (hfin s), Finset.smul_sum]
  · intro g
    ext f s
    show (∑ᶠ s' ∈ π ⁻¹' {s}, f (g⁻¹ • s')) = ∑ᶠ s' ∈ π ⁻¹' {g⁻¹ • s}, f s'
    refine finsum_mem_eq_of_bijOn (fun x => g⁻¹ • x) ⟨fun x hx => ?_, (MulAction.injective g⁻¹).injOn, fun y hy => ?_⟩
      fun x _ => rfl
    · show π (g⁻¹ • x) = g⁻¹ • s
      rw [map_smul, show π x = s from hx]
    · refine ⟨g • y, ?_, inv_smul_smul g y⟩
      show π (g • y) = s
      rw [map_smul, show π y = g⁻¹ • s from hy]
      exact smul_inv_smul g s
namespace DoubleCosetQuotientSum
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
variable {K : Subgroup 𝒢} (a : (Level.triv S K).Act T)

theorem val_eq (f : Fn a S) {g g' : 𝒢} (h : (g : 𝒢 ⧸ K) = g') : f.val g = f.val g' := by
  have hk : g⁻¹ * g' ∈ K := QuotientGroup.eq.1 h
  have : f.val (g * (g⁻¹ * g')) = ((1 : Sˣ) : S) • f.val g := f.2 ⟨_, hk⟩ g
  simpa using this.symm

def toQuot : Fn a S ≃+ (𝒢 ⧸ K → S) where
  toFun f q := f.val q.out
  invFun F := ⟨fun g => F g, fun k g => by
    have : ((g * k.1 : 𝒢) : 𝒢 ⧸ K) = g := QuotientGroup.mk_mul_of_mem g k.2
    show F ((g * k.1 : 𝒢) : 𝒢 ⧸ K) = ((1 : Sˣ) : S) • F g
    simp [this]⟩
  left_inv f := Fn.ext fun g => (val_eq a f (QuotientGroup.out_eq' _).symm).symm
  right_inv F := funext fun q => congrArg F (QuotientGroup.out_eq' q)
  map_add' f f' := rfl

theorem toQuot_coe (f : Fn a S) (g : 𝒢) : toQuot a f (g : 𝒢 ⧸ K) = f.val g :=
  (val_eq a f (QuotientGroup.out_eq' _).symm).symm.symm ▸ rfl

theorem toQuot_alg (s : S) (f : Fn a S) : toQuot a (algebraMap S T s • f) = s • toQuot a f := by
  rw [algebraMap_smul T s f]
  rfl

theorem toQuot_rho (ι : Γ →* 𝒢) : letI : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
    ∀ (γ : Γ) (x : (coef a S ι).V), toQuot a ((coef a S ι).ρ γ x) = (UniformisedCohomology.funRep S Γ (𝒢 ⧸ K)).ρ γ (toQuot a x) := by
  intro γ x
  funext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [toQuot_coe a]
  show Fn.val (a := a) (N := S) x ((ι γ)⁻¹ * g) = toQuot a x (((ι γ⁻¹ * g : 𝒢)) : 𝒢 ⧸ K)
  rw [toQuot_coe a, map_inv]

theorem transl_dbl {H : Type} [Group H] (j : H →* 𝒢) (KH : Subgroup H) (δ : H)
    (hfin : (MulAction.orbit KH (δ : H ⧸ KH)).Finite) (f : 𝒢 → S) (g : 𝒢) :
    transl S (dbl S j KH δ) f g = ∑ᶠ h ∈ MulAction.orbit KH (δ : H ⧸ KH), f (g * j h.out) := by
  unfold dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum,
    LinearMap.sum_apply, Finset.sum_apply]
  simp [transl_single]

theorem sum_eq {H S' A : Type} [Group H] [AddCommMonoid A] (j : H →* 𝒢) (KH : Subgroup H) (δ : H) (m : 𝒢 → S')
    (π₁ π₂ : S' → 𝒢 ⧸ K) (F : 𝒢 ⧸ K → A) (hj : ∀ h, j h ∈ K ↔ h ∈ KH)
    (hc : ∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (j k)⁻¹) (j h)) (hm : Function.Surjective m)
    (hmm : ∀ g g', m g = m g' ↔ g⁻¹ * g' ∈ K ∧ (j δ)⁻¹ * (g⁻¹ * g') * j δ ∈ K)
    (h1 : ∀ g, π₁ (m g) = (g * j δ : 𝒢)) (h2 : ∀ g, π₂ (m g) = (g : 𝒢)) (g : 𝒢) :
    ∑ᶠ s' ∈ π₂ ⁻¹' {(g : 𝒢 ⧸ K)}, F (π₁ s') =
      ∑ᶠ h ∈ MulAction.orbit KH (δ : H ⧸ KH), F ((g * j h.out : 𝒢) : 𝒢 ⧸ K) := by
  have ex : ∀ h ∈ MulAction.orbit KH (δ : H ⧸ KH), ∃ k : H, k ∈ KH ∧ ((k * δ : H) : H ⧸ KH) = h := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k, k.2, rfl⟩
  choose! c hcK hcq using ex
  symm
  refine finsum_mem_eq_of_bijOn (fun h => m (g * j (c h))) ⟨?_, ?_, ?_⟩ ?_
  · intro h hh
    show π₂ _ = _
    rw [h2]
    exact QuotientGroup.mk_mul_of_mem g ((hj _).2 (hcK h hh))
  · intro h hh h' hh' e
    have e2 := ((hmm _ _).1 e).2
    have e3 : (j δ)⁻¹ * ((g * j (c h))⁻¹ * (g * j (c h'))) * j δ = j ((c h * δ)⁻¹ * (c h' * δ)) := by
      simp only [map_mul, map_inv]
      group
    rw [e3, hj] at e2
    rw [← hcq h hh, ← hcq h' hh']
    exact QuotientGroup.eq.2 e2
  · intro s' hs'
    obtain ⟨g', rfl⟩ := hm s'
    have hq : (g' : 𝒢 ⧸ K) = g := by
      rw [← h2]
      exact hs'
    have hx : g⁻¹ * g' ∈ K := QuotientGroup.eq.1 hq.symm
    obtain ⟨k, hk, hcomm⟩ := hc _ hx
    have hh : ((k * δ : H) : H ⧸ KH) ∈ MulAction.orbit KH (δ : H ⧸ KH) := ⟨⟨k, hk⟩, rfl⟩
    refine ⟨_, hh, (hmm _ _).2 ?_⟩
    set c' := c ((k * δ : H) : H ⧸ KH) with hc'
    have hy : (c' * δ)⁻¹ * (k * δ) ∈ KH := QuotientGroup.eq.1 (hcq _ hh)
    have hcK' : j c' ∈ K := (hj _).2 (hcK _ hh)
    have hw : (g * j c')⁻¹ * g' = (j c')⁻¹ * (g⁻¹ * g') := by group
    have hc0 : g⁻¹ * g' * (j k)⁻¹ ∈ K := mul_mem hx (inv_mem ((hj _).2 hk))
    rw [hw]
    refine ⟨mul_mem (inv_mem hcK') hx, ?_⟩
    have hcm := (hcomm (δ⁻¹ * c'⁻¹)).eq
    have e4 : (j δ)⁻¹ * ((j c')⁻¹ * (g⁻¹ * g')) * j δ =
        g⁻¹ * g' * (j k)⁻¹ * j ((c' * δ)⁻¹ * (k * δ)) := by
      have : j ((c' * δ)⁻¹ * (k * δ)) = j (δ⁻¹ * c'⁻¹) * (j k * j δ) := by
        simp only [map_mul, map_inv]
        group
      rw [this, ← mul_assoc _ (j (δ⁻¹ * c'⁻¹)), hcm]
      simp only [map_mul, map_inv]
      group
    rw [e4]
    exact mul_mem hc0 ((hj _).2 hy)
  · intro h hh
    show F _ = F (π₁ _)
    rw [h1]
    congr 1
    refine QuotientGroup.eq.2 ?_
    have e5 : h.out⁻¹ * (c h * δ) ∈ KH :=
      QuotientGroup.eq.1 ((QuotientGroup.out_eq' h).trans (hcq h hh).symm)
    have e6 : (g * j h.out)⁻¹ * (g * j (c h) * j δ) = j (h.out⁻¹ * (c h * δ)) := by
      simp only [map_mul, map_inv]
      group
    rw [e6]
    exact (hj _).2 e5

theorem toQuot_dbl {t : T} {Γ : Type} [Group Γ] [MulAction Γ (𝒢 ⧸ K)] {H : Type} [Group H] (j : H →* 𝒢) (KH : Subgroup H)
    (δ : H) {S' : Type} [MulAction Γ S'] (m : 𝒢 → S') (π₁ π₂ : S' →[Γ] (𝒢 ⧸ K))
    (σ : UniformisedCohomology.funRep S Γ S' ⟶ UniformisedCohomology.funRep S Γ (𝒢 ⧸ K)) (ht : a.op t - dbl S j KH δ ∈ (Level.triv S K).ideal)
    (hfin : (MulAction.orbit KH (δ : H ⧸ KH)).Finite) (hj : ∀ h, j h ∈ K ↔ h ∈ KH)
    (hc : ∀ x ∈ K, ∃ k ∈ KH, ∀ h, Commute (x * (j k)⁻¹) (j h)) (hm : Function.Surjective m)
    (hmm : ∀ g g', m g = m g' ↔ g⁻¹ * g' ∈ K ∧ (j δ)⁻¹ * (g⁻¹ * g') * j δ ∈ K)
    (h1 : ∀ g, π₁ (m g) = (g * j δ : 𝒢)) (h2 : ∀ g, π₂ (m g) = (g : 𝒢))
    (hσ : ∀ (f : S' → S) (s : 𝒢 ⧸ K), (σ.hom f : 𝒢 ⧸ K → S) s = ∑ᶠ s' ∈ π₂ ⁻¹' {s}, f s') (f : Fn a S) :
    toQuot a (t • f) = (UniformisedCohomology.funPull S π₁ ≫ σ).hom (toQuot a f) := by
  funext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have e1 : (t • f).val g = ∑ᶠ h ∈ MulAction.orbit KH (δ : H ⧸ KH), f.val (g * j h.out) := by
    have e0 := Level.Act.congr S ht (f := f.val) f.2
    rw [Fn.smul_val, e0]
    exact transl_dbl j KH δ hfin f.val g
  have e2 := sum_eq j KH δ m (fun s => π₁ s) (fun s => π₂ s) (toQuot a f) hj hc hm hmm h1 h2 g
  simp only [toQuot_coe a] at e2
  rw [toQuot_coe a, e1, ← e2]
  exact (hσ (fun s' => toQuot a f (π₁ s')) _).symm

end DoubleCosetQuotientSum

open DoubleCosetQuotientSum in
theorem heckeActionOnGroupCohomology_holds : HeckeActionOnGroupCohomology := by
  intro S T Γ 𝒢 _ _ _ _ _ ι K a b
  let _ : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
  refine ⟨CochainsForgetAbelian.cohEquiv _ _ (toQuot a) (toQuot_rho a ι) b, fun s x => ?_, ?_⟩
  · have := CochainsForgetAbelian.cohEquiv_map (coef a S ι) (UniformisedCohomology.funRep S Γ (𝒢 ⧸ K)) (toQuot a) (toQuot_rho a ι) b
      (algebraMap S T s • 𝟙 _) (s • 𝟙 _) (fun f => toQuot_alg a s f) x
    rwa [CochainsForgetAbelian.smul_map, CochainsForgetAbelian.smul_map] at this
  · intro t H _ j KH δ S' _ m π₁ π₂ σ ht hfin hj hc hm hmm h1 h2 hσ x
    have := CochainsForgetAbelian.cohEquiv_map (coef a S ι) (UniformisedCohomology.funRep S Γ (𝒢 ⧸ K)) (toQuot a) (toQuot_rho a ι) b
      (t • 𝟙 _) (UniformisedCohomology.funPull S π₁ ≫ σ)
      (fun f => toQuot_dbl a j KH δ m π₁ π₂ σ ht hfin hj hc hm hmm h1 h2 hσ f) x
    rwa [CochainsForgetAbelian.smul_map] at this
end MiddleDegreeVanishing
end
end
section
open MonoidAlgebra
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace QuotientMapOrbitPush
open HeckeGeneratorAction
variable {S G : Type} [CommRing S] [Group G] (K : Subgroup G)

def quotMap : MonoidAlgebra S G →+ (G ⧸ K →₀ S) :=
  (Finsupp.mapDomain.addMonoidHom (QuotientGroup.mk : G → G ⧸ K)).comp (coeffAddEquiv (R := S) (M := G)).toAddMonoidHom

theorem quotMap_single (g : G) (c : S) : quotMap K (single g c) = Finsupp.single (g : G ⧸ K) c := by
  simp [quotMap]

def back : (G ⧸ K →₀ S) →+ MonoidAlgebra S G :=
  (coeffAddEquiv (R := S) (M := G)).symm.toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom Quotient.out)

theorem back_single (q : G ⧸ K) (c : S) : back K (Finsupp.single q c) = single q.out c := by
  simp [back]

variable {K}
theorem sub_back_mem (y : MonoidAlgebra S G) : y - back K (quotMap K y) ∈ (Level.triv S K).ideal := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have := add_mem ha hb
    rwa [sub_add_sub_comm, ← map_add, ← map_add] at this
  | single g c =>
    rw [quotMap_single, back_single]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    have e : single g c - single ((g : G ⧸ K).out) c = single g c * -(single k.1 (1 : S) - 1) := by
      rw [hk, mul_neg, mul_sub, single_mul_single, mul_one, mul_one]
      abel
    rw [e]
    exact Ideal.mul_mem_left _ _ (neg_mem (gen_mem K k.2))

theorem mem_of_quotMap {y : MonoidAlgebra S G} (h : quotMap K y = 0) : y ∈ (Level.triv S K).ideal := by
  simpa [h] using sub_back_mem (K := K) y

variable (S) in
def cosetRepresentativeSum₂ (O : Finset (G ⧸ K)) : MonoidAlgebra S G := ∑ x ∈ O, single x.out 1

theorem mk_mul_out (g : G) (x : G ⧸ K) : ((g * x.out : G) : G ⧸ K) = g • x := by
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rfl

theorem quotMap_single_mul_dsum_eq_sum (g : G) (c : S) (O : Finset (G ⧸ K)) :
    quotMap K (single g c * cosetRepresentativeSum₂ S O) = ∑ x ∈ O, Finsupp.single (g • x) c := by
  simp [cosetRepresentativeSum₂, Finset.mul_sum, single_mul_single, quotMap_single, mk_mul_out]

theorem quotMap_dsum_eq_sum (O : Finset (G ⧸ K)) : quotMap K (cosetRepresentativeSum₂ S O) = ∑ x ∈ O, Finsupp.single x 1 := by
  simp [cosetRepresentativeSum₂, quotMap_single]

theorem cosetRepresentativeSum_mem_hecke {O : Finset (G ⧸ K)} (hO : ∀ k ∈ K, ∀ x ∈ O, k • x ∈ O) :
    cosetRepresentativeSum₂ S O ∈ (Level.triv S K).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    beta_reduce
    rw [gen_eq]
    refine mem_of_quotMap ?_
    rw [sub_mul, one_mul, map_sub, quotMap_single_mul_dsum_eq_sum, quotMap_dsum_eq_sum, sub_eq_zero]
    exact Finset.sum_nbij' (k.1 • ·) (k.1⁻¹ • ·) (fun x hx => hO _ k.2 x hx)
      (fun x hx => hO _ (inv_mem k.2) x hx) (by simp) (by simp) (fun _ _ => rfl)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

theorem quotMap_mul_cosetRepresentativeSum {O : Finset (G ⧸ K)} {φ : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hi : ∀ g, φ g = if (g : G ⧸ K) ∈ O then 1 else 0)
    (y : MonoidAlgebra ℤ G) : quotMap K (y * cosetRepresentativeSum₂ ℤ O) = UnitarySimilitudeShimura.CC.CosetHeckeOperator K φ (quotMap K y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, map_add, map_add, ha, hb]
  | single g c =>
    rw [quotMap_single_mul_dsum_eq_sum, quotMap_single]
    ext z
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    have e1 : ∀ x, (g • x = z) ↔ (g⁻¹ • z = x) := fun x => by
      rw [eq_comm, ← inv_smul_eq_iff, eq_comm]
    rw [UnitarySimilitudeShimura.CC.Hk_apply_eq_sum hφ, Finsupp.sum_single_index (by simp), Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, e1, Finset.sum_ite_eq]
    rw [hk, mul_inv_rev, mul_assoc, (hφ.1 _ (inv_mem k.2) _).1, hi, mk_mul_out]
    split_ifs <;> simp

theorem dsum_commutator_mem_ideal_int {O O' : Finset (G ⧸ K)} {φ φ' : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hφ' : UnitarySimilitudeShimura.HFn K φ')
    (hi : ∀ g, φ g = if (g : G ⧸ K) ∈ O then 1 else 0) (hi' : ∀ g, φ' g = if (g : G ⧸ K) ∈ O' then 1 else 0)
    (hc : UnitarySimilitudeShimura.conv K φ φ' = UnitarySimilitudeShimura.conv K φ' φ) :
    cosetRepresentativeSum₂ ℤ O * cosetRepresentativeSum₂ ℤ O' - cosetRepresentativeSum₂ ℤ O' * cosetRepresentativeSum₂ ℤ O ∈ (Level.triv ℤ K).ideal := by
  refine mem_of_quotMap ?_
  have e : ∀ {O : Finset (G ⧸ K)} {φ : G → ℤ}, UnitarySimilitudeShimura.HFn K φ → (∀ g, φ g = if (g : G ⧸ K) ∈ O then 1 else 0) →
      quotMap K (cosetRepresentativeSum₂ ℤ O) = UnitarySimilitudeShimura.CC.CosetHeckeOperator K φ (quotMap K 1) := fun h h' => by
    rw [← quotMap_mul_cosetRepresentativeSum h h', one_mul]
  rw [map_sub, sub_eq_zero, quotMap_mul_cosetRepresentativeSum hφ' hi', quotMap_mul_cosetRepresentativeSum hφ hi, e hφ hi, e hφ' hi']
  exact LinearMap.congr_fun (UnitarySimilitudeShimura.CC.Hk_comm_of_conv_comm hφ' hφ hc) _

theorem dsum_commutator_mem_ideal {O O' : Finset (G ⧸ K)} {φ φ' : G → ℤ} (hφ : UnitarySimilitudeShimura.HFn K φ) (hφ' : UnitarySimilitudeShimura.HFn K φ')
    (hi : ∀ g, φ g = if (g : G ⧸ K) ∈ O then 1 else 0) (hi' : ∀ g, φ' g = if (g : G ⧸ K) ∈ O' then 1 else 0)
    (hc : UnitarySimilitudeShimura.conv K φ φ' = UnitarySimilitudeShimura.conv K φ' φ) :
    cosetRepresentativeSum₂ S O * cosetRepresentativeSum₂ S O' - cosetRepresentativeSum₂ S O' * cosetRepresentativeSum₂ S O ∈ (Level.triv S K).ideal := by
  have e : ∀ O : Finset (G ⧸ K), mapRingHom G (Int.castRingHom S) (cosetRepresentativeSum₂ ℤ O) = cosetRepresentativeSum₂ S O := fun O => by
    simp [cosetRepresentativeSum₂, map_sum]
  have := map_ideal (S := ℤ) (S' := S) K (Level.triv S K).ideal (mapRingHom G (Int.castRingHom S)) (fun k hk => by
    have e2 : mapRingHom G (Int.castRingHom S) (single k 1 - 1) = single k 1 - 1 := by
      rw [map_sub, map_one]
      simp
    rw [e2]
    exact gen_mem K hk) (dsum_commutator_mem_ideal_int hφ hφ' hi hi' hc)
  rwa [map_sub, map_mul, map_mul, e, e] at this

theorem dbl_eq {H : Type} [Group H] (j : H →* G) {KH : Subgroup H} {δ : H}
    (hfin : (MulAction.orbit KH (δ : H ⧸ KH)).Finite) :
    dbl S j KH δ = mapDomainAlgHom S S j (cosetRepresentativeSum₂ S hfin.toFinset) := by
  unfold dbl cosetRepresentativeSum₂
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
  simp

theorem orbit_stable {δ : G} (hfin : (MulAction.orbit K (δ : G ⧸ K)).Finite) :
    ∀ k ∈ K, ∀ x ∈ hfin.toFinset, k • x ∈ hfin.toFinset := by
  intro k hk x hx
  rw [Set.Finite.mem_toFinset] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨⟨k, hk⟩ * a, by simp [mul_smul]; skip⟩

theorem push_comm {A B : Type} [Group A] [Group B] (j : A →* G) (j' : B →* G) (h : ∀ a b, Commute (j a) (j' b))
    (x : MonoidAlgebra S A) (y : MonoidAlgebra S B) :
    mapDomainAlgHom S S j x * mapDomainAlgHom S S j' y = mapDomainAlgHom S S j' y * mapDomainAlgHom S S j x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | single a r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, add_mul, hc, hd]
    | single b s => simp [single_mul_single, (h a b).eq, mul_comm r s]

end QuotientMapOrbitPush
end MiddleDegreeVanishing
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace CoinducedRetract
open DoubleCosetFunctionExtension
variable {S T Γ₀ 𝒢₀ Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ₀] [Group 𝒢₀] [Group Γ] [Group 𝒢]
variable {ι₀ : Γ₀ →* 𝒢₀} {ι : Γ →* 𝒢} {e : Γ₀ →* Γ} {ε : 𝒢₀ →* 𝒢} {K : Subgroup 𝒢}
variable {a₀ : (Level.triv S (K.comap ε)).Act T} {a : (Level.triv S K).Act T}
theorem kills_retract {X Y : ModuleCat T} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) (t : T)
    (hY : ∀ y : Y, t • y = 0) (x : X) : t • x = 0 := by
  have h₁ : g.hom (f.hom x) = x := by
    have := congrArg (fun m : X ⟶ X => m.hom x) h
    simpa using this
  rw [← h₁, ← map_smul, hY, map_zero]
def resRho (ι₀ : Γ₀ →* 𝒢₀) (a₀ : (Level.triv S (K.comap ε)).Act T) (he : Function.Injective e) :
    Representation T e.range (Fn a₀ S) :=
  MonoidHom.comp (Fn.rho a₀ S ι₀) (MonoidHom.ofInjective he).symm.toMonoidHom
theorem resRho_apply (he : Function.Injective e) (h : Γ₀) (f : Fn a₀ S) :
    resRho ι₀ a₀ he (MonoidHom.ofInjective he h) f = Fn.rho a₀ S ι₀ h f := by
  simp [resRho]
theorem mem_coind (he : Function.Injective e) (φ : Γ → Fn a₀ S) :
    φ ∈ Representation.coindV e.range.subtype (resRho ι₀ a₀ he) ↔ IsEq ι₀ e φ := by
  rw [Representation.mem_coindV]
  constructor
  · intro hφ h γ g
    have := hφ (MonoidHom.ofInjective he h) γ
    rw [resRho_apply] at this
    exact congrArg (fun f : Fn a₀ S => f.val g) this
  · intro hφ r γ
    obtain ⟨h, rfl⟩ := (MonoidHom.ofInjective he).surjective r
    rw [resRho_apply]
    exact Fn.ext fun g => hφ h γ g
abbrev resRep (ι₀ : Γ₀ →* 𝒢₀) (a₀ : (Level.triv S (K.comap ε)).Act T) (he : Function.Injective e) : Rep T e.range :=
  Rep.of (resRho ι₀ a₀ he)
def toCoind (H : GrpHyp ι₀ ι e ε K) (he : Function.Injective e)
    (hop : ∀ s, a.op s = MonoidAlgebra.mapDomain ε (a₀.op s)) :
    coef a S ι ⟶ Rep.coind e.range.subtype (resRep ι₀ a₀ he) :=
  Rep.ofHom
    { toFun := fun f => ⟨down ι ε a₀ f, (mem_coind he _).2 (isEq_down H f)⟩
      map_add' := fun f f' => rfl
      map_smul' := fun t f => Subtype.ext (funext fun γ => down_smul hop t f γ)
      isIntertwining' := fun δ => LinearMap.ext fun f => Subtype.ext (funext fun γ => Fn.ext (a := a₀) fun x => by
        show f.val ((ι δ)⁻¹ * ((ι γ)⁻¹ * ε x)) = f.val ((ι (γ * δ))⁻¹ * ε x)
        simp [mul_assoc]) }
def fromCoind (H : GrpHyp ι₀ ι e ε K) (he : Function.Injective e)
    (hop : ∀ s, a.op s = MonoidAlgebra.mapDomain ε (a₀.op s)) :
    Rep.coind e.range.subtype (resRep ι₀ a₀ he) ⟶ coef a S ι :=
  Rep.ofHom
    { toFun := fun φ => extUp H a φ.1 ((mem_coind he _).1 φ.2)
      map_add' := fun φ ψ => extUp_add H _ _ _ fun γ => rfl
      map_smul' := fun t φ => extUp_smul H hop t _ _ fun γ => rfl
      isIntertwining' := fun δ => LinearMap.ext fun φ => extUp_rho H δ ((mem_coind he _).1 φ.2)
        ((mem_coind he _).1 (Representation.coind e.range.subtype (resRep ι₀ a₀ he).ρ δ φ).2) fun γ => rfl }
theorem from_to (H : GrpHyp ι₀ ι e ε K) (he : Function.Injective e)
    (hop : ∀ s, a.op s = MonoidAlgebra.mapDomain ε (a₀.op s)) :
    fromCoind H he hop ≫ toCoind H he hop = 𝟙 _ := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
  exact Subtype.ext (funext fun γ => down_extUp (a := a) H φ.1 ((mem_coind he _).1 φ.2) γ)
end CoinducedRetract
open DoubleCosetFunctionExtension CoinducedRetract in
theorem simKer : SimKer := by
  intro S T Γ₀ 𝒢₀ Γ 𝒢 _ _ _ _ _ _ _ ι₀ ι e ε K a₀ a t n he hε hn hc hs hop hk b hb
  have H : GrpHyp ι₀ ι e ε K := ⟨hn, hc, hs⟩
  let i₁ : groupCohomology (coef a₀ S ι₀) b ≅ groupCohomology (resRep ι₀ a₀ he) b :=
    groupCohomology.mapIso (MonoidHom.ofInjective he) (LinearEquiv.refl T (Fn a₀ S))
      (fun g => LinearMap.ext fun f => (resRho_apply he g f).symm) b
  let i₂ := groupCohomology.coindIso (resRep ι₀ a₀ he) b
  have hm : groupCohomology.map (A := Rep.coind e.range.subtype (resRep ι₀ a₀ he)) (MonoidHom.id Γ) (fromCoind H he hop) b ≫
      groupCohomology.map (A := coef a S ι) (MonoidHom.id Γ) (toCoind H he hop) b = 𝟙 _ := by
    rw [← groupCohomology.map_id_comp, from_to, groupCohomology.map_id]
  refine kills_retract (i₁.hom ≫ i₂.inv ≫ groupCohomology.map (A := Rep.coind e.range.subtype (resRep ι₀ a₀ he)) (MonoidHom.id Γ) (fromCoind H he hop) b)
    (groupCohomology.map (A := coef a S ι) (MonoidHom.id Γ) (toCoind H he hop) b ≫ i₂.hom ≫ i₁.inv) ?_ t (hk b hb)
  simp only [Category.assoc]
  rw [reassoc_of% hm]
  simp
end MiddleDegreeVanishing
end
end
section
open CategoryTheory groupCohomology
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace CoefficientCoordinatePolynomial
section transfer
variable {R₁ R₂ Γ : Type} [CommRing R₁] [CommRing R₂] [Group Γ]

theorem pi_smul {R : Type} [CommRing R] (T : ShortComplex (ModuleCat.{0} R)) (r : R) (z : T.cycles) :
    T.homologyπ (r • z) = r • T.homologyπ z := T.homologyπ.hom.map_smul r z

theorem i_smul {R : Type} [CommRing R] (T : ShortComplex (ModuleCat.{0} R)) (r : R) (z : T.cycles) :
    T.iCycles (r • z) = r • T.iCycles z := T.iCycles.hom.map_smul r z

theorem d_comm (M : Rep R₁ Γ) (N : Rep R₂ Γ) (Φ : M.V →+ N.V) (hΦ : ∀ g x, Φ (M.ρ g x) = N.ρ g (Φ x)) (i j : ℕ)
    (f : (Fin i → Γ) → M.V) (g : Fin j → Γ) :
    ((inhomogeneousCochains N).d i j).hom (fun x => Φ (f x)) g =
      Φ (((inhomogeneousCochains M).d i j).hom f g) := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    have hM : (inhomogeneousCochains.d M i).hom f g = M.ρ (g 0) (f fun k => g k.succ) +
        Finset.univ.sum fun j : Fin (i + 1) =>
          (-1 : R₁) ^ ((j : ℕ) + 1) • (f : (Fin i → Γ) → M.V) (Fin.contractNth j (· * ·) g) := rfl
    have hN : (inhomogeneousCochains.d N i).hom (fun x => Φ (f x)) g = N.ρ (g 0) (Φ (f fun k => g k.succ)) +
        Finset.univ.sum fun j : Fin (i + 1) =>
          (-1 : R₂) ^ ((j : ℕ) + 1) • Φ ((f : (Fin i → Γ) → M.V) (Fin.contractNth j (· * ·) g)) := rfl
    rw [hM, hN, map_add, map_sum, hΦ]
    simp only [CochainsForgetAbelian.add_sign M N]
  · rw [(inhomogeneousCochains N).shape i j hij, (inhomogeneousCochains M).shape i j hij]
    show (0 : (Fin j → Γ) → N.V) g = Φ ((0 : (Fin j → Γ) → M.V) g)
    simp

theorem kill_transfer {J : Type} [Fintype J] (A : Rep R₁ Γ) (B : Rep R₂ Γ) (u : J → B.V →+ A.V) (v : J → A.V →+ B.V)
    (hu : ∀ j g x, u j (B.ρ g x) = A.ρ g (u j x)) (hv : ∀ j g x, v j (A.ρ g x) = B.ρ g (v j x))
    (hs : ∀ y, ∑ j, v j (u j y) = y) (q : R₁) (q' : R₂) (hq : ∀ j y, u j (q' • y) = q • u j y) (b : ℕ)
    (h : ∀ x : groupCohomology A b, q • x = 0) (x : groupCohomology B b) : q' • x = 0 := by
  obtain ⟨z, rfl⟩ := UniformisedCohomology.ShortComplexDuality.pi_surj ((inhomogeneousCochains B).sc b) x
  set y : (Fin b → Γ) → B.V := ((inhomogeneousCochains B).sc b).iCycles z with hy
  have hcyc : ∀ g, ((inhomogeneousCochains B).d b ((ComplexShape.up ℕ).next b)).hom y g = 0 := fun g =>
    congrFun (UniformisedCohomology.ShortComplexDuality.g_i ((inhomogeneousCochains B).sc b) z) g
  have key : ∀ j, ∃ e : (Fin ((ComplexShape.up ℕ).prev b) → Γ) → A.V,
      ((inhomogeneousCochains A).d _ b).hom e = fun g => q • u j (y g) := fun j => by
    obtain ⟨w, hw⟩ := UniformisedCohomology.ShortComplexDuality.exists_cycle ((inhomogeneousCochains A).sc b) (fun g => u j (y g)) (by
      funext g
      refine (d_comm B A (u j) (hu j) _ _ y g).trans ?_
      rw [hcyc g, map_zero]
      rfl)
    have h0 := (pi_smul ((inhomogeneousCochains A).sc b) q w).trans (h (((inhomogeneousCochains A).sc b).homologyπ w))
    obtain ⟨e, he⟩ := (UniformisedCohomology.ShortComplexDuality.pi_eq_zero ((inhomogeneousCochains A).sc b) _).1 h0
    refine ⟨e, he.trans ?_⟩
    rw [i_smul, hw]
    rfl
  choose e he using key
  refine (pi_smul ((inhomogeneousCochains B).sc b) q' z).symm.trans ?_
  refine (UniformisedCohomology.ShortComplexDuality.pi_eq_zero ((inhomogeneousCochains B).sc b) _).2 ⟨fun x => ∑ j, v j (e j x), ?_⟩
  rw [i_smul, ← hy]
  funext g
  have e1 : (fun x => ∑ j, v j (e j x)) = ∑ j, fun x => v j (e j x) := by
    funext x; simp
  show ((inhomogeneousCochains B).d _ b).hom (fun x => ∑ j, v j (e j x)) g = q' • y g
  rw [e1, map_sum, Finset.sum_apply]
  simp only [d_comm A B (v _) (hv _), he]
  rw [← hs (q' • y g)]
  simp only [hq]
end transfer
section coords
variable {S S' T T' Γ 𝒢 : Type} [Field S] [Field S'] [Algebra S S'] [CommRing T] [Algebra S T] [CommRing T']
  [Algebra S' T'] [Group Γ] [Group 𝒢] {K : Subgroup 𝒢}
  (a : (Level.triv S K).Act T) (a' : (Level.triv S' K).Act T')

theorem mem_triv {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {f : 𝒢 → N} :
    f ∈ (Level.triv R K).sub N ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g :=
  ⟨fun h k hk g => (h ⟨k, hk⟩ g).trans (one_smul R _), fun h k g => (h k.1 k.2 g).trans (one_smul R _).symm⟩

theorem val_mul {R T₀ N : Type} [CommRing R] [CommRing T₀] [Algebra R T₀] [AddCommGroup N] [Module R N]
    {b : (Level.triv R K).Act T₀} (f : Fn b N) {k : 𝒢} (hk : k ∈ K) (g : 𝒢) : f.val (g * k) = f.val g :=
  mem_triv.1 (show f.val ∈ (Level.triv R K).sub N from f.2) k hk g

def coordFn (φ : S' →ₗ[S] S) : Fn a' S' →+ Fn a S where
  toFun f := ⟨fun g => φ (f.val g), mem_triv.2 fun k hk g => by
    show φ (f.val _) = _
    rw [val_mul f hk g]⟩
  map_zero' := Fn.ext fun _ => map_zero φ
  map_add' _ _ := Fn.ext fun _ => map_add φ _ _

def unitFn (β : S') : Fn a S →+ Fn a' S' where
  toFun f := ⟨fun g => f.val g • β, mem_triv.2 fun k hk g => by
    show f.val _ • β = _
    rw [val_mul f hk g]⟩
  map_zero' := Fn.ext fun _ => zero_smul S β
  map_add' _ _ := Fn.ext fun _ => add_smul _ _ β

theorem transl_coord (φ : S' →ₗ[S] S) (m : MonoidAlgebra S 𝒢) (f : 𝒢 → S') (g : 𝒢) :
    φ (transl S' (MonoidAlgebra.mapRingHom 𝒢 (algebraMap S S') m) f g) = transl S m (fun x => φ (f x)) g := by
  induction m using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single h c =>
    rw [MonoidAlgebra.mapRingHom_single, transl_single, transl_single, smul_eq_mul (algebraMap S S' c),
      ← Algebra.smul_def c (f (g * h)), map_smul]

variable {a a'}

theorem coord_op (φ : S' →ₗ[S] S) {t : T} {t' : T'}
    (h : a'.op t' - MonoidAlgebra.mapRingHom 𝒢 (algebraMap S S') (a.op t) ∈ (Level.triv S' K).ideal)
    (f : Fn a' S') : coordFn a a' φ (t' • f) = t • coordFn a a' φ f := Fn.ext fun g => by
  show φ (transl S' (a'.op t') f.val g) = transl S (a.op t) (fun x => φ (f.val x)) g
  rw [Level.Act.congr S' h (show f.val ∈ (Level.triv S' K).sub S' from f.2), transl_coord]

theorem coord_poly (φ : S' →ₗ[S] S) {I : Type} {t : I → T} {t' : I → T'}
    (h : ∀ i, a'.op (t' i) - MonoidAlgebra.mapRingHom 𝒢 (algebraMap S S') (a.op (t i)) ∈ (Level.triv S' K).ideal)
    (Q : MvPolynomial I ℤ) : ∀ f : Fn a' S', coordFn a a' φ (MvPolynomial.aeval t' Q • f) =
      MvPolynomial.aeval t Q • coordFn a a' φ f := by
  induction Q using MvPolynomial.induction_on with
  | C n =>
    intro f
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  | add p q hp hq =>
    intro f
    simp only [map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    intro f
    simp only [map_mul, MvPolynomial.aeval_X, mul_smul, hp, coord_op φ (h i)]

theorem sum_coord {J : Type} [Fintype J] (bs : Module.Basis J S S') (y : Fn a' S') :
    ∑ j, unitFn a a' (bs j) (coordFn a a' (bs.coord j) y) = y := Fn.ext fun g => by
  have e : ∀ (s : Finset J) (w : J → Fn a' S'), (∑ j ∈ s, w j).val g = ∑ j ∈ s, (w j).val g := fun s w => by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
      rfl
  rw [e]
  exact bs.sum_repr (y.val g)
end coords
end CoefficientCoordinatePolynomial

theorem coefCh : HeckeCoefficientChange := by
  intro S S' T T' Γ 𝒢 I _ _ _ _ _ _ _ _ _ _ ι K a a' t t' Q n ht h b hb x
  exact CoefficientCoordinatePolynomial.kill_transfer (coef a S ι) (coef a' S' ι) (fun j => CoefficientCoordinatePolynomial.coordFn a a' ((Module.finBasis S S').coord j))
    (fun j => CoefficientCoordinatePolynomial.unitFn a a' (Module.finBasis S S' j)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (CoefficientCoordinatePolynomial.sum_coord _) (MvPolynomial.aeval t Q) (MvPolynomial.aeval t' Q)
    (fun j y => CoefficientCoordinatePolynomial.coord_poly _ ht Q y) b (h b hb) x
end MiddleDegreeVanishing
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MiddleDegreeVanishing.FunctionModuleTranslation
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
theorem transl_comp {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] (u : A →ₗ[S] B)
    (x : MonoidAlgebra S 𝒢) (f : 𝒢 → A) : transl B x (fun g => u (f g)) = fun g => u (transl A x f g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => funext g; simp
  | add x y hx hy =>
    funext g
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  | single h c => funext g; simp [transl_single]
section
variable {L : Level S 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B]
  [Module S B] (u : A →ₗ[S] B)
def fnPost (f : Fn a A) : Fn a B := (⟨fun g => u (f.val g), fun k g => by
  show u (f.val _) = _ • u (f.val _)
  rw [show f.val (g * k) = _ from f.2 k g, map_smul]
  rfl⟩ : L.sub B)
def fnMap : EquivariantRepMap (MonoidHom.id Γ) (coef a A ι) (coef a B ι) where
  l :=
    { toFun := fnPost a u
      map_add' := fun f f' => Fn.ext (a := a) fun g => map_add u (Fn.val (a := a) f g) (Fn.val (a := a) f' g)
      map_smul' := fun t f => Fn.ext (a := a) fun g =>
        (congrFun (transl_comp u (a.op t) (Fn.val (a := a) f)) g).symm }
  h _ _ := rfl
end
theorem coh_sum {A B : Rep T Γ} {J : Type} (s : Finset J) (φ : EquivariantRepMap (MonoidHom.id Γ) A B)
    (ψ : J → EquivariantRepMap (MonoidHom.id Γ) A B) (h : ∀ x, φ.l x = ∑ j ∈ s, (ψ j).l x) (n : ℕ) (x : groupCohomology A n) :
    φ.coh n x = ∑ j ∈ s, (ψ j).coh n x := by
  have h0 : ∀ (c : J → (A ⟶ B)) (y : A.V) (J' : Finset J), (∑ j ∈ J', c j).hom y = ∑ j ∈ J', (c j).hom y := by
    intro c y J'
    classical induction J' using Finset.induction with
    | empty => rfl
    | insert b J' hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, Rep.add_hom, ← ih]
      rfl
  let c₀ : A ⟶ B := φ.hom
  let c : J → (A ⟶ B) := fun j => (ψ j).hom
  have h1 : c₀ = ∑ j ∈ s, c j := by
    apply Rep.hom_ext
    ext y
    exact (h y).trans (h0 c y s).symm
  let F := cochainsFunctor T Γ ⋙ HomologicalComplex.homologyFunctor (ModuleCat T) _ n
  have h2 : F.map c₀ = ∑ j ∈ s, F.map (c j) := by
    rw [h1, F.map_sum]
  have h3 := congr($(h2).hom x)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h3
  exact h3
section
variable {K' K : Subgroup 𝒢} {Δ : Type} [Group Δ] (a' : (Level.triv S K').Act T) (π : K →* Δ)
structure Datum : Prop where
  incl : K' ≤ K
  kern : ∀ k : K, π k = 1 ↔ k.1 ∈ K'
  surj : Function.Surjective π
  comm : ∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : S) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈
    (Level.triv S K').ideal
variable {a' π} (D : Datum a' π) (ι : Γ →* 𝒢)
def IsEquiv (π : K →* Δ) (N : Rep S Δ) (f : 𝒢 → N.V) : Prop := ∀ (k : K) g, f (g * k) = N.ρ (π k)⁻¹ (f g)
include D in
theorem smul_isEquiv (N : Rep S Δ) (t : T) {f : Fn a' N.V} (hf : IsEquiv π N f.val) :
    IsEquiv π N (t • f).val := fun k g => by
  have h1 := Level.Act.congr N.V (D.comm t k k.2) f.2
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply] at h1
  have h2 : transl N.V (MonoidAlgebra.single k.1 (1 : S)) f.1 = fun g => N.ρ (π k)⁻¹ (f.val g) := by
    funext g
    rw [transl_single, one_smul]
    exact hf k g
  rw [h2, transl_comp] at h1
  have h3 := congrFun h1 g
  rw [transl_single, one_smul] at h3
  exact h3
def modM (N : Rep S Δ) : Submodule T (Fn a' N.V) where
  carrier := {f | IsEquiv π N f.val}
  add_mem' {f f'} hf hf' k g := by
    show f.val _ + f'.val _ = N.ρ _ (f.val g + f'.val g)
    rw [hf k g, hf' k g, map_add]
  zero_mem' k g := (map_zero (N.ρ (π k)⁻¹)).symm
  smul_mem' t f hf := smul_isEquiv D N t hf
def equivariantFunctionRep (N : Rep S Δ) : Rep T Γ := Rep.of ((Fn.rho a' N.V ι).subrepresentation (modM D N) fun γ f hf k g => by
  show f.val _ = N.ρ _ (f.val _)
  rw [← mul_assoc]
  exact hf k _)
def mkM (N : Rep S Δ) (f : 𝒢 → N.V) (hf : IsEquiv π N f) : (equivariantFunctionRep D ι N).V :=
  ⟨(⟨f, fun k g => by
    have h1 : π ⟨k.1, D.incl k.2⟩ = 1 := (D.kern _).2 k.2
    have h2 := hf ⟨k.1, D.incl k.2⟩ g
    rw [h1, inv_one, map_one] at h2
    simpa [Level.triv] using h2⟩ : (Level.triv S K').sub N.V), hf⟩
def equivariantFunctionVal {N : Rep S Δ} (f : (equivariantFunctionRep D ι N).V) : 𝒢 → N.V := Fn.val (a := a') f.1
theorem isEquiv_equivariantFunctionVal {N : Rep S Δ} (f : (equivariantFunctionRep D ι N).V) : IsEquiv π N (equivariantFunctionVal D ι f) := f.2
theorem equivariantFunctionRep_ext {N : Rep S Δ} {f f' : (equivariantFunctionRep D ι N).V} (h : ∀ g, equivariantFunctionVal D ι f g = equivariantFunctionVal D ι f' g) : f = f' :=
  Subtype.ext (Fn.ext (a := a') h)
def equivariantFunctionIncl (N : Rep S Δ) : EquivariantRepMap (MonoidHom.id Γ) (equivariantFunctionRep D ι N) (coef a' N.V ι) := ⟨(modM D N).subtype, fun _ _ => rfl⟩
def mapM {A B : Rep S Δ} (φ : EquivariantRepMap (MonoidHom.id Δ) A B) : EquivariantRepMap (MonoidHom.id Γ) (equivariantFunctionRep D ι A) (equivariantFunctionRep D ι B) where
  l := ((fnMap a' ι φ.l).l.comp (modM D A).subtype).codRestrict (modM D B) fun f k g => by
    exact (congrArg φ.l (f.2 k g)).trans (φ.h _ _)
  h _ _ := rfl
theorem mapM_val {A B : Rep S Δ} (φ : EquivariantRepMap (MonoidHom.id Δ) A B) (f : (equivariantFunctionRep D ι A).V) (g : 𝒢) :
    equivariantFunctionVal D ι ((mapM D ι φ).l f) g = φ.l (equivariantFunctionVal D ι f g) := rfl
end
end MiddleDegreeVanishing.FunctionModuleTranslation
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps MiddleDegreeVanishing.FunctionModuleTranslation
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MiddleDegreeVanishing.CosetTrivialization
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
variable {K' K : Subgroup 𝒢} {Δ : Type} [Group Δ] {a' : (Level.triv S K').Act T} {π : K →* Δ}
variable (D : Datum a' π) (ι : Γ →* 𝒢) {N' : Type} [AddCommGroup N'] [Module S N']
def cosetPart (K : Subgroup 𝒢) (g : 𝒢) : K :=
  ⟨(Quotient.out (g : 𝒢 ⧸ K))⁻¹ * g, QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : 𝒢 ⧸ K))⟩
theorem coset_mul (g : 𝒢) : Quotient.out (g : 𝒢 ⧸ K) * (cosetPart K g).1 = g := by simp [cosetPart]
theorem coset_mk (g : 𝒢) (k : K) : ((g * k : 𝒢) : 𝒢 ⧸ K) = g := QuotientGroup.mk_mul_of_mem g k.2
theorem coset_right (g : 𝒢) (k : K) : cosetPart K (g * k) = cosetPart K g * k :=
  Subtype.ext (by simp only [cosetPart, coset_mk, Subgroup.coe_mul, mul_assoc])
def exactM {A B C : Rep S Δ} (E : RepShortExact A B C) : RepShortExact (equivariantFunctionRep D ι A) (equivariantFunctionRep D ι B) (equivariantFunctionRep D ι C) where
  i := mapM D ι E.i
  p := mapM D ι E.p
  inj f f' h := equivariantFunctionRep_ext D ι fun g => E.inj (congrArg (equivariantFunctionVal D ι · g) h)
  ex f := by
    constructor
    · intro h
      have h1 : ∀ g, ∃ x, E.i.l x = equivariantFunctionVal D ι f g := fun g =>
        (E.ex _).1 (congrArg (equivariantFunctionVal D ι · g) h)
      choose u hu using h1
      have h2 : IsEquiv π A u := fun k g => E.inj (by
        rw [hu]
        refine (isEquiv_equivariantFunctionVal D ι f k g).trans ?_
        rw [← hu g]
        exact (E.i.h _ _).symm)
      exact ⟨mkM D ι A u h2, equivariantFunctionRep_ext D ι hu⟩
    · rintro ⟨x, rfl⟩
      refine equivariantFunctionRep_ext D ι fun g => ?_
      exact E.ex.apply_apply_eq_zero _
  surj f := by
    choose s hs using E.surj
    let u : 𝒢 → B.V := fun g => B.ρ (π (cosetPart K g))⁻¹ (s (equivariantFunctionVal D ι f (Quotient.out (g : 𝒢 ⧸ K))))
    have h1 : IsEquiv π B u := fun k g => by
      simp only [u]
      rw [coset_right, coset_mk, map_mul, mul_inv_rev, map_mul]
      rfl
    refine ⟨mkM D ι B u h1, equivariantFunctionRep_ext D ι fun g => ?_⟩
    have h2 := isEquiv_equivariantFunctionVal D ι f (cosetPart K g) (Quotient.out (g : 𝒢 ⧸ K))
    rw [coset_mul] at h2
    refine ((E.p.h _ _).trans ?_).trans h2.symm
    rw [hs]
    rfl
def projOne (N : Rep S Δ) : (coind1 N).V →ₗ[S] N.V := LinearMap.proj (φ := fun _ : Δ => N.V) (1 : Δ)
def evalOne (N : Rep S Δ) : EquivariantRepMap (MonoidHom.id Γ) (equivariantFunctionRep D ι (coind1 N)) (coef a' N.V ι) :=
  ⟨(fnMap a' ι (projOne N)).l ∘ₗ (modM D (coind1 N)).subtype, fun _ _ => rfl⟩
theorem evalOne_val (N : Rep S Δ) (f : (equivariantFunctionRep D ι (coind1 N)).V) (g : 𝒢) :
    Fn.val (a := a') ((evalOne D ι N).l f) g = (equivariantFunctionVal D ι f g : Δ → N.V) 1 := rfl
theorem coind_eval (N : Rep S Δ) (f : (equivariantFunctionRep D ι (coind1 N)).V) (g : 𝒢) (k : K) :
    (equivariantFunctionVal D ι f g : Δ → N.V) (π k) = (equivariantFunctionVal D ι f (g * (k⁻¹ : K).1) : Δ → N.V) 1 := by
  have h1 := isEquiv_equivariantFunctionVal D ι f k⁻¹ g
  rw [h1]
  show _ = (equivariantFunctionVal D ι f g : Δ → N.V) (1 * (π k⁻¹)⁻¹)
  simp
theorem fn_right (f : Fn a' N') {κ : 𝒢} (h : κ ∈ K') (g : 𝒢) : f.val (g * κ) = f.val g := by
  have := f.2 ⟨κ, h⟩ g
  simpa [Level.triv, Fn.val] using this
theorem evalOne_bij (N : Rep S Δ) : Function.Bijective (evalOne D ι N).l := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => equivariantFunctionRep_ext D ι fun g => funext fun x => ?_
    obtain ⟨k, rfl⟩ := D.surj x
    rw [coind_eval, ← evalOne_val, hf]
    rfl
  · intro h
    let σ := Function.surjInv D.surj
    have hσ : ∀ x, π (σ x) = x := Function.surjInv_eq D.surj
    let u : 𝒢 → (coind1 N).V := fun g x => Fn.val (a := a') h (g * (σ x).1⁻¹)
    have h1 : IsEquiv π (coind1 N) u := fun k g => funext fun x => by
      show Fn.val (a := a') h _ = Fn.val (a := a') h (g * (σ (x * (π k)⁻¹)).1⁻¹)
      let k₂ : K := (k * (σ x)⁻¹)⁻¹ * (σ (x * (π k)⁻¹))⁻¹
      have h2 : k₂.1 ∈ K' := (D.kern k₂).1 (by simp [k₂, hσ])
      have h3 : g * (σ (x * (π k)⁻¹)).1⁻¹ = g * k * (σ x).1⁻¹ * k₂.1 := by
        simp [k₂, mul_assoc]
      rw [h3, fn_right _ h2]
    refine ⟨mkM D ι (coind1 N) u h1, Fn.ext (a := a') fun g => ?_⟩
    have h2 : (σ 1).1⁻¹ ∈ K' := K'.inv_mem ((D.kern _).1 (hσ 1))
    exact fn_right _ h2 g
def toTriv (a : (Level.triv S K).Act T) (hop : ∀ s, a.op s = a'.op s) :
    EquivariantRepMap (MonoidHom.id Γ) (coef a S ι) (equivariantFunctionRep D ι (Rep.trivial S Δ S)) where
  l :=
    { toFun := fun f => mkM D ι _ (Fn.val (a := a) f) fun k g => by
        have := (show Fn a S from f).2 k g
        simpa [Level.triv, Fn.val] using this
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => equivariantFunctionRep_ext D ι fun g => by
        show transl S (a.op t) _ g = transl S (a'.op t) _ g
        rw [hop]
        rfl }
  h _ _ := rfl
theorem toTriv_bij (a : (Level.triv S K).Act T) (hop : ∀ s, a.op s = a'.op s) :
    Function.Bijective (toTriv D ι a hop).l := by
  constructor
  · intro f f' h
    exact Fn.ext (a := a) fun g => congrArg (equivariantFunctionVal D ι · g) h
  · intro m
    refine ⟨(⟨equivariantFunctionVal D ι m, fun k g => ?_⟩ : (Level.triv S K).sub S), rfl⟩
    have := isEquiv_equivariantFunctionVal D ι m k g
    simpa [Level.triv] using this
end MiddleDegreeVanishing.CosetTrivialization
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps MiddleDegreeVanishing.FunctionModuleTranslation MiddleDegreeVanishing.CosetTrivialization
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MiddleDegreeVanishing.FunctionAnnihilationDescent
variable {S T Γ 𝒢 : Type} [Field S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
theorem fn_sum_val {L : Level S 𝒢} {a : L.Act T} {V J : Type} [AddCommGroup V] [Module S V] (s : Finset J)
    (c : J → Fn a V) (g : 𝒢) : Fn.val (∑ j ∈ s, c j) g = ∑ j ∈ s, Fn.val (c j) g := by
  classical induction s using Finset.induction with
  | empty => rfl
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    rfl
theorem kill_fn {L : Level S 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) (V : Type) [AddCommGroup V] [Module S V]
    [Module.Finite S V] (t : T) (b : ℕ) (hk : ∀ x : coh a S ι b, t • x = 0)
    (x : groupCohomology (coef a V ι) b) : t • x = 0 := by
  let B := Module.finBasis S V
  let c := fun i => fnMap a ι (B.coord i)
  let e := fun i => fnMap a ι (LinearMap.toSpanSingleton S V (B i))
  let u := fun i => fnMap a ι (LinearMap.toSpanSingleton S V (B i) ∘ₗ B.coord i)
  let d : EquivariantRepMap (MonoidHom.id Γ) (coef a V ι) (coef a V ι) := ⟨LinearMap.id, fun _ _ => rfl⟩
  have h1 := coh_sum Finset.univ d u (fun f => Fn.ext (a := a) fun g => by
    rw [fn_sum_val]
    exact (B.sum_repr _).symm) b x
  rw [coh_id d (fun _ => rfl) (fun _ => rfl)] at h1
  rw [h1, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← coh_comp (c i) (e i) (u i) (fun _ => rfl) (fun _ => rfl), ← map_smul, hk, map_zero]
section
variable {K' K : Subgroup 𝒢} {Δ : Type} [Group Δ] [Finite Δ] {a' : (Level.triv S K').Act T} {π : K →* Δ}
variable (D : Datum a' π) (ι : Γ →* 𝒢) {t : T} {n : ℕ}
theorem coh_zero_inj {A B : Rep T Γ} (φ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : Function.Injective φ.l) :
    Function.Injective (φ.coh 0) := fun x y e => cohomologyZeroIncl_injective A (h (by rw [← cohomologyZeroIncl_coh, ← cohomologyZeroIncl_coh, e]))
theorem kill_coind (hk : ∀ b < n, ∀ x : coh a' S ι b, t • x = 0) (N : Rep S Δ) [Module.Finite S N.V] {b : ℕ}
    (hb : b < n) (x : groupCohomology (equivariantFunctionRep D ι (coind1 N)) b) : t • x = 0 :=
  coh_inj _ (evalOne_bij D ι N) b _ (by rw [map_smul]; exact kill_fn a' ι N.V t b (hk b hb) _)
theorem kill_all (hk : ∀ b < n, ∀ x : coh a' S ι b, t • x = 0) (b : ℕ) : b < n → ∀ (N : Rep S Δ),
    Module.Finite S N.V → ∀ x : groupCohomology (equivariantFunctionRep D ι N) b, t ^ (b + 1) • x = 0 := by
  induction b with
  | zero =>
    intro hb N _ x
    let E := exactM D ι (dimensionShiftShortExact N)
    have : Module.Finite S (coind1 N).V := inferInstanceAs (Module.Finite S (Δ → N.V))
    refine coh_zero_inj E.i E.inj (?_ : E.i.coh 0 _ = E.i.coh 0 0)
    rw [map_zero, zero_add, pow_one, map_smul]
    exact kill_coind D ι hk N hb _
  | succ b ih =>
    intro hb N _ x
    let E := exactM D ι (dimensionShiftShortExact N)
    have : Module.Finite S (coind1 N).V := inferInstanceAs (Module.Finite S (Δ → N.V))
    have : Module.Finite S (shift N).V :=
      inferInstanceAs (Module.Finite S ((Δ → N.V) ⧸ LinearMap.range (toCo N).l))
    have h1 : E.i.coh (b + 1) (t • x) = 0 := by
      rw [map_smul]
      exact kill_coind D ι hk N hb _
    obtain ⟨y, hy⟩ := (E.ex1 b _).1 h1
    rw [pow_succ, mul_smul, ← hy, ← map_smul, ih (by omega) (shift N) inferInstance, map_zero]
include D in
theorem descent (a : (Level.triv S K).Act T) (hop : ∀ s, a.op s = a'.op s) (hk : KillsBelow a' S ι t n) :
    KillsBelow a S ι (t ^ n) n := fun b hb x => by
  have : Module.Finite S (Rep.trivial S Δ S).V := inferInstanceAs (Module.Finite S S)
  refine coh_inj _ (toTriv_bij D ι a hop) b _ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ n from hb)
  rw [map_smul, add_comm, pow_add, mul_smul, kill_all D ι hk b hb _ inferInstance, smul_zero]
end
end MiddleDegreeVanishing.FunctionAnnihilationDescent
namespace MiddleDegreeVanishing
theorem hsLevel : HsLevel := by
  intro S T Γ 𝒢 _ _ _ _ _ ι K' K a' a t n hle hnorm hfin hop hcomm hk
  have : (K'.subgroupOf K).Normal := ⟨fun x hx y => by
    simpa [Subgroup.mem_subgroupOf] using hnorm y.1 y.2 x.1 (Subgroup.mem_subgroupOf.1 hx)⟩
  have : Finite (K ⧸ K'.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  exact FunctionAnnihilationDescent.descent (π := QuotientGroup.mk' (K'.subgroupOf K))
    ⟨hle, fun k => by simp [Subgroup.mem_subgroupOf], QuotientGroup.mk'_surjective _, hcomm⟩ ι a hop hk
end MiddleDegreeVanishing
end
end
section
open MonoidAlgebra
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace DoubleCosetOrbits
open HeckeGeneratorAction QuotientMapOrbitPush UnitarySimilitudeShimura UnitarySimilitudeShimura.LocalHeckeLift
section loc
variable {E : Type} [Field E] [NumberField E] {w : AdelicSymplecticBasics.Pl E} {i i' : ℕ}

theorem mem_doubleCoset_of_isMinusculeDiagonal {δ : GL (Fin 4) (AdelicSymplecticBasics.Fv E w)} (h : IsMinusculeDiagonal₂ w i δ) : δ ∈ HeckeDoubleCoset₂ w 4 i := by
  obtain ⟨ϖ, h1, h2⟩ := h
  refine ⟨1, (mem_kos _).1 (one_mem _), 1, (mem_kos _).1 (one_mem _), ϖ, h1, ?_⟩
  simp [h2]

theorem orbit_eq {δ : GLw w 4} (h : δ ∈ HeckeDoubleCoset₂ w 4 i) :
    MulAction.orbit (KOs w 4) (δ : GLw w 4 ⧸ KOs w 4) = {x | x.out ∈ HeckeDoubleCoset₂ w 4 i} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 4) (k.1 * δ)
    have e0 : (k • (δ : GLw w 4 ⧸ KOs w 4)) = ((k.1 * δ : GLw w 4) : GLw w 4 ⧸ KOs w 4) := rfl
    show (k • (δ : GLw w 4 ⧸ KOs w 4)).out ∈ HeckeDoubleCoset₂ w 4 i
    rw [e0, e]
    exact mul_mem_Tset_right hc (mul_mem_Tset_left k.2 h)
  · intro hx
    obtain ⟨u, hu, v, hv, e⟩ := exists_eq_mul_mul_of_mem_Tset hx h
    refine ⟨⟨u, hu⟩, ?_⟩
    show ((u * δ : GLw w 4) : GLw w 4 ⧸ KOs w 4) = x
    rw [← QuotientGroup.out_eq' x, e]
    exact (QuotientGroup.mk_mul_of_mem _ hv).symm

theorem orbit_fin {δ : GLw w 4} (h : δ ∈ HeckeDoubleCoset₂ w 4 i) :
    (MulAction.orbit (KOs w 4) (δ : GLw w 4 ⧸ KOs w 4)).Finite := by
  rw [orbit_eq h]
  exact (heckeFunction_heckeIndicator (w := w) (N := 4) i).2.subset fun x hx => by simp [HeckeIndicator₂, Set.indicator, show x.out ∈ HeckeDoubleCoset₂ w 4 i from hx]

theorem heckeIndicator_eq_ite_mem_orbit {δ : GLw w 4} (h : δ ∈ HeckeDoubleCoset₂ w 4 i) (hf : (MulAction.orbit (KOs w 4) (δ : GLw w 4 ⧸ KOs w 4)).Finite)
    (g : GLw w 4) : HeckeIndicator₂ w 4 i g = if (g : GLw w 4 ⧸ KOs w 4) ∈ hf.toFinset then 1 else 0 := by
  have e : (g : GLw w 4 ⧸ KOs w 4) ∈ hf.toFinset ↔ g ∈ HeckeDoubleCoset₂ w 4 i := by
    rw [Set.Finite.mem_toFinset, orbit_eq h]
    obtain ⟨c, hc, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KOs w 4) g
    show (g : GLw w 4 ⧸ KOs w 4).out ∈ HeckeDoubleCoset₂ w 4 i ↔ _
    rw [e]
    exact ⟨fun h => by simpa using mul_mem_Tset_right (inv_mem hc) h, fun h => mul_mem_Tset_right hc h⟩
  by_cases hg : g ∈ HeckeDoubleCoset₂ w 4 i
  · simp [HeckeIndicator₂, hg, e]
  · simp [HeckeIndicator₂, hg, e]

theorem loc_comm (S : Type) [CommRing S] {δ δ' : GLw w 4} (h : δ ∈ HeckeDoubleCoset₂ w 4 i) (h' : δ' ∈ HeckeDoubleCoset₂ w 4 i') :
    cosetRepresentativeSum₂ S (orbit_fin h).toFinset * cosetRepresentativeSum₂ S (orbit_fin h').toFinset -
      cosetRepresentativeSum₂ S (orbit_fin h').toFinset * cosetRepresentativeSum₂ S (orbit_fin h).toFinset ∈ (Level.triv S (KOs w 4)).ideal :=
  dsum_commutator_mem_ideal (heckeFunction_heckeIndicator i) (heckeFunction_heckeIndicator i') (heckeIndicator_eq_ite_mem_orbit h _) (heckeIndicator_eq_ite_mem_orbit h' _) (conv_comm (heckeFunction_heckeIndicator i) (heckeFunction_heckeIndicator i'))

theorem dbl_congr (S : Type) [CommRing S] {G : Type} [Group G] (j : GLw w 4 →* G) {δ δ' : GLw w 4}
    (h : δ ∈ HeckeDoubleCoset₂ w 4 i) (h' : δ' ∈ HeckeDoubleCoset₂ w 4 i) : dbl S j (KOs w 4) δ = dbl S j (KOs w 4) δ' := by
  unfold dbl
  rw [orbit_eq h, orbit_eq h']
end loc

section prod
variable {E ι : Type} [Field E] [NumberField E] [DecidableEq ι] (w : ι → AdelicSymplecticBasics.Pl E)

abbrev LocalGeneralLinearProduct : Type := ∀ v, GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v))
abbrev MaximalCompactProduct₂ : Subgroup (LocalGeneralLinearProduct w) := Subgroup.pi Set.univ fun v => KOs (w v) 4
abbrev jProd (v : ι) : GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v)) →* LocalGeneralLinearProduct w :=
  MonoidHom.mulSingle (fun v => GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v))) v

theorem jProd_mem (v : ι) : ∀ k ∈ KOs (w v) 4, jProd w v k ∈ MaximalCompactProduct₂ w := fun k hk u _ => by
  by_cases e : u = v
  · subst e
    simpa using hk
  · simp [Pi.mulSingle_eq_of_ne e, one_mem]

theorem jProd_comm (v : ι) : ∀ x ∈ MaximalCompactProduct₂ w, ∃ k ∈ KOs (w v) 4, ∀ h, Commute (x * (jProd w v k)⁻¹) (jProd w v h) := by
  intro x hx
  refine ⟨x v, hx v trivial, fun h => ?_⟩
  funext u
  by_cases e : u = v
  · subst e
    simp [Commute.eq]
  · simp [Commute.eq, Pi.mulSingle_eq_of_ne e]

theorem jProd_commute {v v' : ι} (e : v ≠ v') (a : GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v))) (b : GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v'))) :
    Commute (jProd w v a) (jProd w v' b) := by
  funext u
  by_cases h : u = v
  · subst h
    simp [Pi.mulSingle_eq_of_ne e]
  · simp [Pi.mulSingle_eq_of_ne h]

variable (S : Type) [CommRing S] {w}

theorem dbl_mem {v : ι} {i : ℕ} {δ : GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v))} (h : IsMinusculeDiagonal₂ (w v) i δ) :
    dbl S (jProd w v) (KOs (w v) 4) δ ∈ (Level.triv S (MaximalCompactProduct₂ w)).hecke := by
  rw [dbl_eq _ (orbit_fin (mem_doubleCoset_of_isMinusculeDiagonal h))]
  exact push_mem _ (jProd_mem w v) (jProd_comm w v) (cosetRepresentativeSum_mem_hecke (orbit_stable _))

theorem dbl_comm {v v' : ι} {i i' : ℕ} {δ : GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v))} {δ' : GL (Fin 4) (AdelicSymplecticBasics.Fv E (w v'))}
    (h : IsMinusculeDiagonal₂ (w v) i δ) (h' : IsMinusculeDiagonal₂ (w v') i' δ') :
    dbl S (jProd w v) (KOs (w v) 4) δ * dbl S (jProd w v') (KOs (w v') 4) δ' -
      dbl S (jProd w v') (KOs (w v') 4) δ' * dbl S (jProd w v) (KOs (w v) 4) δ ∈ (Level.triv S (MaximalCompactProduct₂ w)).ideal := by
  rw [dbl_eq _ (orbit_fin (mem_doubleCoset_of_isMinusculeDiagonal h)), dbl_eq _ (orbit_fin (mem_doubleCoset_of_isMinusculeDiagonal h'))]
  by_cases e : v = v'
  · subst e
    rw [← map_mul, ← map_mul, ← map_sub]
    exact push_ideal _ (jProd_mem w v) (loc_comm S (mem_doubleCoset_of_isMinusculeDiagonal h) (mem_doubleCoset_of_isMinusculeDiagonal h'))
  · rw [push_comm (jProd w v) (jProd w v') (jProd_commute w e), sub_self]
    exact zero_mem _
end prod
end DoubleCosetOrbits
open DoubleCosetOrbits

theorem actLoc : ActLoc := by
  intro S _ E _ _ ι _ _ w
  let D : ι × ℕ → MonoidAlgebra S (LocalGeneralLinearProduct w) := fun p =>
    if h : ∃ δ, IsMinusculeDiagonal₂ (w p.1) p.2 δ then dbl S (jProd w p.1) (UnitarySimilitudeShimura.KOs (w p.1) 4) h.choose else 0
  have hD : ∀ p, D p ∈ (Level.triv S (MaximalCompactProduct₂ w)).hecke := fun p => by
    by_cases h : ∃ δ, IsMinusculeDiagonal₂ (w p.1) p.2 δ
    · simpa only [D, dif_pos h] using dbl_mem S h.choose_spec
    · simpa only [D, dif_neg h] using zero_mem _
  have hc : ∀ p q, D p * D q - D q * D p ∈ (Level.triv S (MaximalCompactProduct₂ w)).ideal := fun p q => by
    by_cases h : ∃ δ, IsMinusculeDiagonal₂ (w p.1) p.2 δ
    · by_cases h' : ∃ δ, IsMinusculeDiagonal₂ (w q.1) q.2 δ
      · simpa only [D, dif_pos h, dif_pos h'] using dbl_comm S h.choose_spec h'.choose_spec
      · simp [D, dif_neg h']
    · simp [D, dif_neg h]
  obtain ⟨a, ha⟩ := HeckeGeneratorAction.act_of_comm (MaximalCompactProduct₂ w) D hD hc
  refine ⟨a, fun v i δ _ hδ => ?_⟩
  have h : ∃ δ, IsMinusculeDiagonal₂ (w (v, i).1) (v, i).2 δ := ⟨δ, hδ⟩
  have e : D (v, i) = dbl S (jProd w v) (UnitarySimilitudeShimura.KOs (w v) 4) δ := by
    simp only [D, dif_pos h]
    exact dbl_congr S _ (mem_doubleCoset_of_isMinusculeDiagonal h.choose_spec) (mem_doubleCoset_of_isMinusculeDiagonal hδ)
  simpa only [e] using ha (v, i)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory
noncomputable section
namespace ModularityOverCMFields
namespace SumConstantFunctions
variable {T Γ : Type} [CommRing T] [Group Γ]

def sumHom (X : Type) [MulAction Γ X] [Fintype X] (M : Rep T Γ) : ArithmeticGroupCohomology.funRep X M ⟶ M :=
  Rep.ofHom ⟨{ toFun := fun F => ∑ y : X, F y,
                map_add' := fun _ _ => by simp [Finset.sum_add_distrib],
                map_smul' := fun _ _ => by simp [Finset.smul_sum] }, fun γ => LinearMap.ext fun F => by
    have h : ∑ y : X, M.ρ γ (F (γ⁻¹ • y)) = ∑ y : X, M.ρ γ (F y) :=
      Equiv.sum_comp (MulAction.toPerm γ⁻¹) (fun y => M.ρ γ (F y))
    show ∑ y : X, (ArithmeticGroupCohomology.funRho X M γ F) y = M.ρ γ (∑ y : X, F y)
    rw [map_sum]
    exact h⟩

theorem const_sum (X : Type) [MulAction Γ X] [Fintype X] (M : Rep T Γ) :
    ArithmeticGroupCohomology.constHom X M ≫ sumHom X M = (Fintype.card X : T) • 𝟙 M := by
  apply Rep.hom_ext
  ext m
  show ∑ _y : X, m = (Fintype.card X : T) • m
  simp [Nat.cast_smul_eq_nsmul]

theorem const_inj (X : Type) [MulAction Γ X] [Fintype X] (M : Rep T Γ) (h : IsUnit (Fintype.card X : T)) (j : ℕ) :
    Function.Injective (groupCohomology.map (MonoidHom.id Γ) (ArithmeticGroupCohomology.constHom X M) j).hom := by
  intro a b hab
  have key : ∀ c : groupCohomology M j,
      groupCohomology.map (MonoidHom.id Γ) (sumHom X M) j
        (groupCohomology.map (MonoidHom.id Γ) (ArithmeticGroupCohomology.constHom X M) j c) = (Fintype.card X : T) • c := by
    intro c
    rw [← MiddleDegreeVanishing.CochainsForgetAbelian.smul_map, ← const_sum, groupCohomology.map_id_comp]
    rfl
  have h2 : (Fintype.card X : T) • a = (Fintype.card X : T) • b := by
    rw [← key, ← key]
    exact congrArg _ hab
  exact h.smul_left_cancel.1 h2

end SumConstantFunctions
end ModularityOverCMFields
namespace ArithmeticGroupCohomology
open ModularityOverCMFields.SumConstantFunctions in
theorem resInj : ResInj := by
  intro T Γ _ _ H M hH hu j
  classical
  have : Finite (Γ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ H) := Fintype.ofFinite _
  have hP : ∀ γ : Γ, γ ∈ H ↔ γ • ((1 : Γ) : Γ ⧸ H) = ((1 : Γ) : Γ ⧸ H) := fun γ => by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [QuotientGroup.eq]
    simp
  have htr : ∀ y : Γ ⧸ H, ∃ γ : Γ, γ • ((1 : Γ) : Γ ⧸ H) = y := fun y => by
    induction y using QuotientGroup.induction_on with
    | H z => exact ⟨z, by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]⟩
  have hc : IsUnit (Fintype.card (Γ ⧸ H) : T) := by
    rwa [← Nat.card_eq_fintype_card]
  have hb := ShapiroFreeRep.bij_all (Γ ⧸ H) ((1 : Γ) : Γ ⧸ H) H hP htr j M
  have hi := const_inj (Γ ⧸ H) M hc j
  rw [← ShapiroFreeRep.clause (Γ ⧸ H) ((1 : Γ) : Γ ⧸ H) H hP M j]
  intro a b hab
  exact hi (hb.1 hab)
end ArithmeticGroupCohomology
end
end
