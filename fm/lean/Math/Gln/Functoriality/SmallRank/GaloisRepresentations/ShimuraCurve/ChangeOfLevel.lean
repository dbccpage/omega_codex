import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
open scoped Classical
open UnitarySimilitudeShimura (HFn hk subgroupFixedVectors trOn rt DoubleCosetFunctions)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TraceSeparation
section lv
variable {Γ : Type} [Group Γ] {K K₁ : Subgroup Γ} {R V : Type} [Field R] [AddCommGroup V] [Module R V]

def hR (K : Subgroup Γ) (ρ : Γ →* Module.End R V) (φ : Γ → R) : Module.End R V :=
  ∑ᶠ δ : Γ ⧸ K, φ δ.out • ρ δ.out

theorem trOn_eq' {U : Submodule R V} {f : Module.End R V} (h : ∀ x ∈ U, f x ∈ U) :
    trOn U f = LinearMap.trace R U (f.restrict h) := dif_pos h

theorem mem_fix {ρ : Γ →* Module.End R V} {x : V} : x ∈ subgroupFixedVectors K ρ ↔ ∀ a ∈ K, ρ a x = x :=
  ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a a.2⟩

theorem out_inv {X : Type} (K : Subgroup Γ) (F : Γ → X) (hF : ∀ a ∈ K, ∀ g, F (g * a) = F g) (g : Γ) :
    F ((g : Γ ⧸ K).out) = F g := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [hh]; exact hF _ h.2 _

theorem hR_eq_finsum {ρ : Γ →* Module.End R V} {φ : Γ → R} (hf : {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite) (x : V) :
    hR K ρ φ x = ∑ᶠ δ : Γ ⧸ K, φ δ.out • ρ δ.out x := by
  have h' : (Function.support fun δ : Γ ⧸ K => φ δ.out • ρ δ.out).Finite :=
    hf.subset fun δ h hφ => h (by simp [hφ])
  exact ((LinearMap.applyₗ x : Module.End R V →ₗ[R] V).toAddMonoidHom).map_finsum h'

theorem supp_fin {X : Type} [Zero X] (hle : K ≤ K₁) [Finite (K₁ ⧸ K.subgroupOf K₁)] {φ : Γ → X}
    (hr : ∀ a ∈ K₁, ∀ g, φ (g * a) = φ g) (hf : {δ : Γ ⧸ K₁ | φ δ.out ≠ 0}.Finite) :
    {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite := by
  let e := Subgroup.quotientEquivProdOfLE hle
  refine ((hf.prod (Set.finite_univ (α := K₁ ⧸ K.subgroupOf K₁))).preimage e.injective.injOn).subset ?_
  intro δ hδ
  refine ⟨?_, trivial⟩
  have : (e δ).1 = ((δ.out : Γ) : Γ ⧸ K₁) := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  change φ (e δ).1.out ≠ 0
  rw [this]
  rwa [out_inv K₁ φ hr]

theorem e_symm (hle : K ≤ K₁) (δ : Γ ⧸ K₁) (c : K₁ ⧸ K.subgroupOf K₁) :
    (Subgroup.quotientEquivProdOfLE hle).symm (δ, c) = ((δ.out * (c.out : Γ) : Γ) : Γ ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

def tE (K K₁ : Subgroup Γ) [Fintype (K₁ ⧸ K.subgroupOf K₁)] (ρ : Γ →* Module.End R V) : Module.End R V :=
  ∑ c : K₁ ⧸ K.subgroupOf K₁, ρ (c.out : Γ)

theorem hR_eq_hR_tE (hle : K ≤ K₁) [Fintype (K₁ ⧸ K.subgroupOf K₁)] {ρ : Γ →* Module.End R V} {φ : Γ → R}
    (hr : ∀ a ∈ K₁, ∀ g, φ (g * a) = φ g) (hf : {δ : Γ ⧸ K₁ | φ δ.out ≠ 0}.Finite) {x : V}
    (hx : x ∈ subgroupFixedVectors K ρ) : hR K ρ φ x = hR K₁ ρ φ (tE K K₁ ρ x) := by
  rw [hR_eq_finsum (supp_fin hle hr hf), hR_eq_finsum hf]
  let e := Subgroup.quotientEquivProdOfLE hle
  let F : Γ ⧸ K → V := fun δ => φ δ.out • ρ δ.out x
  have hF : ∀ g : Γ, F (g : Γ ⧸ K) = φ g • ρ g x := fun g => by
    have h1 := out_inv K φ (fun a ha => hr a (hle ha)) g
    have h2 := out_inv K (fun g => ρ g x) (fun a ha g => by
      rw [map_mul, Module.End.mul_apply, mem_fix.1 hx a ha]) g
    simp only [F, h1, h2]
  have hs : (Function.support (F ∘ e.symm)).Finite := by
    refine Set.Finite.subset ((supp_fin hle hr hf).preimage e.symm.injective.injOn) ?_
    intro p hp hφ
    exact hp (by simp [F, hφ])
  change ∑ᶠ δ, F δ = _
  rw [← finsum_comp_equiv e.symm]
  refine (finsum_curry (F ∘ e.symm) hs).trans ?_
  refine finsum_congr fun δ₁ => ?_
  rw [finsum_eq_sum_of_fintype]
  simp only [Function.comp, e, e_symm, hF, tE, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hr _ c.out.2, map_mul, Module.End.mul_apply]

theorem relativeTrace_mem_fixedVectors [Fintype (K₁ ⧸ K.subgroupOf K₁)] {ρ : Γ →* Module.End R V} {x : V}
    (hx : x ∈ subgroupFixedVectors K ρ) : tE K K₁ ρ x ∈ subgroupFixedVectors K₁ ρ := by
  refine mem_fix.2 fun a ha => ?_
  let G : K₁ ⧸ K.subgroupOf K₁ → V := fun c => ρ (c.out : Γ) x
  have hG : ∀ g : K₁, G (g : K₁ ⧸ K.subgroupOf K₁) = ρ (g : Γ) x := fun g => by
    refine out_inv (K.subgroupOf K₁) (fun g : K₁ => ρ (g : Γ) x) (fun b hb g => ?_) g
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
    rw [mem_fix.1 hx _ (Subgroup.mem_subgroupOf.1 hb)]
  have hS : tE K K₁ ρ x = ∑ c, G c := by simp [tE, G, LinearMap.sum_apply]
  let σ : Equiv.Perm (K₁ ⧸ K.subgroupOf K₁) := MulAction.toPerm (⟨a, ha⟩ : K₁)
  have hσ : ∀ c, ρ a (G c) = G (σ c) := fun c => by
    have : σ c = ((⟨a, ha⟩ * c.out : K₁) : K₁ ⧸ K.subgroupOf K₁) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [this, hG]
    simp [G]
  rw [hS, map_sum, Finset.sum_congr rfl fun c _ => hσ c, Equiv.sum_comp σ]

theorem tE_eq_index_smul {ρ : Γ →* Module.End R V} [Fintype (K₁ ⧸ K.subgroupOf K₁)] {x : V} (hx : x ∈ subgroupFixedVectors K₁ ρ) :
    tE K K₁ ρ x = ((K.subgroupOf K₁).index : R) • x := by
  simp only [tE, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun c _ => mem_fix.1 hx _ c.out.2]
  rw [Finset.sum_const, Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

theorem heckeOperator_mem_fixedVectors₂ {ρ : Γ →* Module.End R V} {φ : Γ → R} (hl : ∀ a ∈ K, ∀ g, φ (a * g) = φ g)
    (hr : ∀ a ∈ K, ∀ g, φ (g * a) = φ g) (hf : {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite) {x : V}
    (hx : x ∈ subgroupFixedVectors K ρ) : hR K ρ φ x ∈ subgroupFixedVectors K ρ := by
  refine mem_fix.2 fun a ha => ?_
  let G : Γ ⧸ K → V := fun δ => φ δ.out • ρ δ.out x
  have hG : ∀ g : Γ, G (g : Γ ⧸ K) = φ g • ρ g x := fun g => by
    have h1 := out_inv K φ hr g
    have h2 := out_inv K (fun g => ρ g x) (fun a ha g => by
      rw [map_mul, Module.End.mul_apply, mem_fix.1 hx a ha]) g
    simp only [G, h1, h2]
  let σ : Equiv.Perm (Γ ⧸ K) := MulAction.toPerm a
  have hσ : ∀ δ, ρ a (G δ) = G (σ δ) := fun δ => by
    have : σ δ = ((a * δ.out : Γ) : Γ ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' δ]
      rfl
    rw [this, hG]
    simp [G, hl a ha, Module.End.mul_apply]
  have hs : (Function.support G).Finite := hf.subset fun δ h hφ => h (by simp [G, hφ])
  rw [hR_eq_finsum hf]
  change ρ a (∑ᶠ δ, G δ) = ∑ᶠ δ, G δ
  refine (((ρ a).toAddMonoidHom).map_finsum hs).trans ?_
  change ∑ᶠ δ, ρ a (G δ) = _
  simp_rw [hσ]
  exact finsum_comp_equiv σ

theorem hR_mem_of_invariant {ρ : Γ →* Module.End R V} {φ : Γ → R} {P : Submodule R V} (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P)
    (hf : {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite) {x : V} (hx : x ∈ P) : hR K ρ φ x ∈ P := by
  rw [hR_eq_finsum hf]
  exact finsum_induction (· ∈ P) P.zero_mem (fun _ _ => P.add_mem) fun δ => P.smul_mem _ (hP _ _ hx)

theorem trace_hecke_eq_index_mul_trace (hle : K ≤ K₁) [(K.subgroupOf K₁).FiniteIndex] (ρ : Γ →* Module.End R V) (P : Submodule R V)
    (hP : ∀ g, ∀ x ∈ P, ρ g x ∈ P) (b : Module.End R V) (hb : ∀ g, b * ρ g = ρ g * b) (hbP : ∀ x ∈ P, b x ∈ P)
    [FiniteDimensional R ↥(subgroupFixedVectors K ρ ⊓ P)] {φ : Γ → R} (hl : ∀ a ∈ K₁, ∀ g, φ (a * g) = φ g)
    (hr : ∀ a ∈ K₁, ∀ g, φ (g * a) = φ g) (hf : {δ : Γ ⧸ K₁ | φ δ.out ≠ 0}.Finite) :
    trOn (subgroupFixedVectors K ρ ⊓ P) (hR K ρ φ * b) =
      ((K.subgroupOf K₁).index : R) * trOn (subgroupFixedVectors K₁ ρ ⊓ P) (hR K₁ ρ φ * b) := by
  have : Fintype (K₁ ⧸ K.subgroupOf K₁) := Fintype.ofFinite _
  set W := subgroupFixedVectors K ρ ⊓ P
  set W₁ := subgroupFixedVectors K₁ ρ ⊓ P
  have hW : W₁ ≤ W := fun x hx => ⟨mem_fix.2 fun a ha => mem_fix.1 hx.1 a (hle ha), hx.2⟩
  have : FiniteDimensional R W₁ := Submodule.finiteDimensional_of_le hW
  have bfix : ∀ {L : Subgroup Γ} {x}, x ∈ subgroupFixedVectors L ρ → b x ∈ subgroupFixedVectors L ρ := fun hx => mem_fix.2 fun a ha => by
    rw [← Module.End.mul_apply, ← hb, Module.End.mul_apply, mem_fix.1 hx a ha]
  have hE : ∀ x ∈ W, tE K K₁ ρ x ∈ W₁ := fun x hx => ⟨relativeTrace_mem_fixedVectors hx.1, by
    simp only [tE, LinearMap.sum_apply]
    exact P.sum_mem fun c _ => hP _ _ hx.2⟩
  have hB : ∀ x ∈ W₁, (hR K₁ ρ φ * b) x ∈ W₁ := fun x hx =>
    ⟨heckeOperator_mem_fixedVectors₂ hl hr hf (bfix hx.1), hR_mem_of_invariant hP hf (hbP x hx.2)⟩
  have hbE : ∀ x, tE K K₁ ρ (b x) = b (tE K K₁ ρ x) := fun x => by
    simp only [tE, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hb]
  have hA' : ∀ x ∈ W, (hR K ρ φ * b) x = (hR K₁ ρ φ * b) (tE K K₁ ρ x) := fun x hx => by
    rw [Module.End.mul_apply, hR_eq_hR_tE hle hr hf (bfix hx.1), hbE]; rfl
  have hA : ∀ x ∈ W, (hR K ρ φ * b) x ∈ W := fun x hx => by
    rw [hA' x hx]; exact hW (hB _ (hE x hx))
  rw [trOn_eq' hA, trOn_eq' hB]
  let Er : W →ₗ[R] W₁ := (tE K K₁ ρ ∘ₗ W.subtype).codRestrict W₁ fun x => hE x x.2
  have h1 : (hR K ρ φ * b).restrict hA = Submodule.inclusion hW ∘ₗ ((hR K₁ ρ φ * b).restrict hB ∘ₗ Er) :=
    LinearMap.ext fun x => Subtype.ext (hA' x x.2)
  have h2 : ((hR K₁ ρ φ * b).restrict hB ∘ₗ Er) ∘ₗ Submodule.inclusion hW =
      ((K.subgroupOf K₁).index : R) • (hR K₁ ρ φ * b).restrict hB := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change (hR K₁ ρ φ * b) (tE K K₁ ρ x) = ((K.subgroupOf K₁).index : R) • (hR K₁ ρ φ * b) x
    rw [tE_eq_index_smul x.2.1, map_smul]
  rw [h1, LinearMap.trace_comp_comm', h2, map_smul, smul_eq_mul]

end lv
end TraceSeparation

theorem lv : TraceChangeOfLevel := by
  intro Γ _ K K₁ R V _ _ _ _ ρ b hle hfi hfd hb φ hφ
  have hc : hk K ρ φ = TraceSeparation.hR K ρ (fun g => (φ g : R)) := finsum_congr fun δ => (Int.cast_smul_eq_zsmul R _ _).symm
  have hc₁ : hk K₁ ρ φ = TraceSeparation.hR K₁ ρ (fun g => (φ g : R)) := finsum_congr fun δ => (Int.cast_smul_eq_zsmul R _ _).symm
  have hf₀ := TraceSeparation.supp_fin hle (fun a ha g => (hφ.1 a ha g).2) hφ.2
  refine ⟨⟨fun a ha g => hφ.1 a (hle ha) g, hf₀⟩, ?_⟩
  have : FiniteDimensional R ↥(subgroupFixedVectors K ρ ⊓ ⊤) := by rw [inf_top_eq]; exact hfd
  have := TraceSeparation.trace_hecke_eq_index_mul_trace hle ρ ⊤ (fun _ _ _ => trivial) b hb (fun _ _ => trivial) (φ := fun g => (φ g : R))
    (fun a ha g => by rw [(hφ.1 a ha g).1]) (fun a ha g => by rw [(hφ.1 a ha g).2])
    (hφ.2.subset fun δ h h0 => h (by simp [h0]))
  rw [inf_top_eq, inf_top_eq] at this
  rw [hc, hc₁]; exact this

theorem levelChange_trace_holds : LVc := by
  intro Γ _ Δ K K₁ hle hfi hfd φ hφ
  have hf₀ := TraceSeparation.supp_fin hle (fun a ha g => (hφ.1 a ha g).2) hφ.2
  refine ⟨⟨fun a ha g => hφ.1 a (hle ha) g, hf₀⟩, ?_⟩
  let P : Submodule ℂ (Γ → ℂ) :=
    { carrier := {f | ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x}
      add_mem' := fun ha hb γ h x => by simp [ha γ h x, hb γ h x]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c f hf γ h x => by simp [hf γ h x] }
  have : FiniteDimensional ℂ ↥(subgroupFixedVectors K (rt Γ) ⊓ P) := hfd
  have := TraceSeparation.trace_hecke_eq_index_mul_trace (R := ℂ) hle (rt Γ) P (fun g x hx γ hγ y => by
    have := hx γ hγ (y * g)
    simpa [rt, mul_assoc] using this) 1 (fun _ => by simp) (fun _ h => h) (φ := φ)
    (fun a ha g => (hφ.1 a ha g).1) (fun a ha g => (hφ.1 a ha g).2) hφ.2
  simp only [mul_one] at this
  exact this
end HilbertGaloisRepresentation
end
end
section
open scoped Classical Matrix
open UnitarySimilitudeShimura (trOn rt DoubleCosetFunctions)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TraceSeparation
section
variable {Γ : Type} [Group Γ] (Δ K : Subgroup Γ)

def dcS : Setoid Γ where
  r g h := ∃ γ ∈ Δ, ∃ b ∈ K, h = γ * g * b
  iseqv := ⟨fun g => ⟨1, one_mem _, 1, one_mem _, by simp⟩,
    fun {g h} ⟨γ, hγ, b, hb, e⟩ => ⟨γ⁻¹, inv_mem hγ, b⁻¹, inv_mem hb, by rw [e]; group⟩,
    fun {g h k} ⟨γ, hγ, b, hb, e⟩ ⟨γ', hγ', b', hb', e'⟩ =>
      ⟨γ' * γ, mul_mem hγ' hγ, b * b', mul_mem hb hb', by rw [e', e]; group⟩⟩

abbrev DoubleCosetSpace : Type := Quotient (dcS Δ K)

variable {Δ K}

theorem finite_doubleCosetSpace (h : Fin2 Δ K) : Finite (DoubleCosetSpace Δ K) := by
  obtain ⟨X, hX⟩ := h.f1
  refine Finite.of_surjective (fun a : X => (Quotient.mk _ a.1 : DoubleCosetSpace Δ K)) fun q => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    obtain ⟨γ, hγ, a, ha, b, hb, e⟩ := hX g
    exact ⟨⟨a, ha⟩, Quotient.sound ⟨γ, hγ, b, hb, e⟩⟩

theorem automorphicForm_eq_of_doubleCoset_rel {y : Γ → ℂ} (hy : y ∈ DoubleCosetFunctions K Δ) {g h : Γ} (e : (dcS Δ K).r g h) : y g = y h := by
  obtain ⟨γ, hγ, b, hb, rfl⟩ := e
  have h1 : y (γ * g * b) = y (γ * g) := congrFun (mem_fix.1 hy.1 b hb) _
  rw [h1, hy.2 γ hγ]

theorem automorphicForm_eq_of_doubleCoset_mk_eq {y : Γ → ℂ} (hy : y ∈ DoubleCosetFunctions K Δ) {g h : Γ}
    (e : (Quotient.mk (dcS Δ K) g) = Quotient.mk (dcS Δ K) h) : y g = y h :=
  automorphicForm_eq_of_doubleCoset_rel hy (Quotient.exact e)

theorem doubleCoset_rel_mul_central {c : Γ} (hc : c ∈ Subgroup.center Γ) {g h : Γ} (e : (dcS Δ K).r g h) :
    (dcS Δ K).r (g * c) (h * c) := by
  obtain ⟨γ, hγ, b, hb, rfl⟩ := e
  refine ⟨γ, hγ, b, hb, ?_⟩
  rw [mul_assoc (γ * g), Subgroup.mem_center_iff.1 hc b]
  simp only [mul_assoc]

def pc (c : Γ) (hc : c ∈ Subgroup.center Γ) : Equiv.Perm (DoubleCosetSpace Δ K) where
  toFun := Quotient.map (· * c) fun _ _ e => doubleCoset_rel_mul_central hc e
  invFun := Quotient.map (· * c⁻¹) fun _ _ e => doubleCoset_rel_mul_central (inv_mem hc) e
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h g => simp [Quotient.map_mk]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h g => simp [Quotient.map_mk]

theorem centralPerm_pow_mk {c : Γ} (hc : c ∈ Subgroup.center Γ) (k : ℕ) (g : Γ) :
    ((pc c hc : Equiv.Perm (DoubleCosetSpace Δ K)) ^ k) (Quotient.mk _ g) = Quotient.mk _ (g * c ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ, ← mul_assoc]
    rfl

theorem x5a (h : Fin2 Δ K) {y : Γ → ℂ} (hy : y ∈ DoubleCosetFunctions K Δ) (h0 : y ≠ 0) :
    ∃ e, 0 < e ∧ ∀ c ∈ Subgroup.center Γ, ∀ z : ℂ, rt Γ c y = z • y → z ^ e = 1 := by
  have := finite_doubleCosetSpace h
  refine ⟨Nat.card (Equiv.Perm (DoubleCosetSpace Δ K)), Nat.card_pos, fun c hc z hz => ?_⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have hk : ∀ k : ℕ, ∀ g, y (g * c ^ k) = z ^ k * y g := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro g
      have h1 : y (g * c ^ k * c) = z * y (g * c ^ k) := congrFun hz _
      rw [pow_succ, ← mul_assoc, h1, ih, pow_succ]; ring
  have h2 : y (g * c ^ Nat.card (Equiv.Perm (DoubleCosetSpace Δ K))) = y g := by
    refine automorphicForm_eq_of_doubleCoset_mk_eq hy ?_
    rw [← centralPerm_pow_mk hc, pow_card_eq_one']; rfl
  rw [hk] at h2
  exact mul_right_cancel₀ hg (by rw [h2, one_mul])

def ind (d : DoubleCosetSpace Δ K) : Γ → ℂ := fun g => if Quotient.mk _ g = d then 1 else 0

theorem ind_mem (d : DoubleCosetSpace Δ K) : ind d ∈ DoubleCosetFunctions K Δ := by
  refine ⟨mem_fix.2 fun b hb => funext fun x => ?_, fun γ hγ x => ?_⟩
  · have : (Quotient.mk (dcS Δ K) (x * b)) = Quotient.mk _ x :=
      (Quotient.sound ⟨1, one_mem _, b, hb, by simp⟩ : Quotient.mk (dcS Δ K) x = _).symm
    change ind d (x * b) = ind d x
    simp only [ind, this]
  · have : (Quotient.mk (dcS Δ K) (γ * x)) = Quotient.mk _ x :=
      (Quotient.sound ⟨γ, hγ, 1, one_mem _, by simp⟩ : Quotient.mk (dcS Δ K) x = _).symm
    simp only [ind, this]

theorem ind_rat (d : DoubleCosetSpace Δ K) (g : Γ) : ∃ q : ℚ, ind d g = q := by
  by_cases h : Quotient.mk (dcS Δ K) g = d
  · exact ⟨1, by simp [ind, h]⟩
  · exact ⟨0, by simp [ind, h]⟩

def rationalEigenvalueAlgebra {D : Type} [Fintype D] (v : D → ℂ) : Subalgebra ℚ ℂ where
  carrier := {c | ∃ P : Matrix D D ℚ, (algebraMap ℚ ℂ).mapMatrix P *ᵥ v = c • v}
  mul_mem' := by
    rintro a b ⟨P, hP⟩ ⟨Q, hQ⟩
    refine ⟨P * Q, ?_⟩
    rw [map_mul, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, hP, smul_smul, mul_comm]
  add_mem' := by
    rintro a b ⟨P, hP⟩ ⟨Q, hQ⟩
    refine ⟨P + Q, ?_⟩
    rw [map_add, Matrix.add_mulVec, hP, hQ, add_smul]
  algebraMap_mem' q := ⟨Matrix.diagonal fun _ => q, by
    ext i
    simp [Matrix.mulVec_diagonal]⟩

theorem finiteDimensional_rationalEigenvalueAlgebra {D : Type} [Fintype D] {v : D → ℂ} (h0 : v ≠ 0) :
    FiniteDimensional ℚ (Subalgebra.toSubmodule (rationalEigenvalueAlgebra v)) := by
  obtain ⟨d, hd⟩ := Function.ne_iff.1 h0
  have hd' : v d ≠ 0 := hd
  let χ : Matrix D D ℚ →ₗ[ℚ] ℂ :=
    { toFun := fun P => ((algebraMap ℚ ℂ).mapMatrix P *ᵥ v) d / v d
      map_add' := fun P Q => by simp only [map_add, Matrix.add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun r P => by
        have : (algebraMap ℚ ℂ).mapMatrix (r • P) = r • (algebraMap ℚ ℂ).mapMatrix P := by
          ext i j; simp [Rat.smul_def]
        simp [this, Matrix.smul_mulVec, smul_div_assoc] }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range χ) ?_
  rintro c ⟨P, hP⟩
  refine ⟨P, ?_⟩
  change ((algebraMap ℚ ℂ).mapMatrix P *ᵥ v) d / v d = c
  rw [hP]
  simp [hd']

theorem x5b (h : Fin2 Δ K) {y : Γ → ℂ} (hy : y ∈ DoubleCosetFunctions K Δ) (h0 : y ≠ 0) {Λ : Type}
    (τ : Λ → Module.End ℂ (Γ → ℂ)) (lam : Λ → ℂ) (hτ : ∀ x, ∀ f ∈ DoubleCosetFunctions K Δ, τ x f ∈ DoubleCosetFunctions K Δ ∧
    ((∀ g, ∃ q : ℚ, f g = q) → ∀ g, ∃ q : ℚ, τ x f g = q)) (he : ∀ x, τ x y = lam x • y) :
    ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ x, lam x ∈ M := by
  have := finite_doubleCosetSpace h
  have : Fintype (DoubleCosetSpace Δ K) := Fintype.ofFinite _
  let v : DoubleCosetSpace Δ K → ℂ := fun d => y d.out
  have hv : ∀ g, v (Quotient.mk _ g) = y g := fun g => automorphicForm_eq_of_doubleCoset_mk_eq hy (Quotient.out_eq _)
  have hv0 : v ≠ 0 := fun e => h0 (funext fun g => by rw [← hv, e]; rfl)
  have hdec : y = ∑ d, v d • ind d := funext fun g => by
    simp [ind, Finset.sum_apply, hv]
  have hq : ∀ x (i d : DoubleCosetSpace Δ K), ∃ q : ℚ, τ x (ind d) i.out = q := fun x i d =>
    (hτ x _ (ind_mem d)).2 (ind_rat d) _
  choose A hA using hq
  have hlam : ∀ x, lam x ∈ rationalEigenvalueAlgebra v := fun x => by
    refine ⟨Matrix.of fun i d => A x i d, funext fun i => ?_⟩
    have h2 : τ x y = ∑ d, v d • τ x (ind d) := by
      conv_lhs => rw [hdec]
      simp [map_sum]
    have h3 : (∑ d, v d * (A x i d : ℂ)) = lam x * v i := by
      have := congrFun (he x) i.out
      rw [h2, Finset.sum_apply] at this
      simpa [hA] using this
    rw [Pi.smul_apply, smul_eq_mul, ← h3]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [mul_comm]
  have hfd := finiteDimensional_rationalEigenvalueAlgebra hv0
  have hfd' : FiniteDimensional ℚ (rationalEigenvalueAlgebra v) := hfd
  let Mf := (rationalEigenvalueAlgebra v).toIntermediateField fun x hx => (rationalEigenvalueAlgebra v).inv_mem_of_algebraic (x := ⟨x, hx⟩)
    ((Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : rationalEigenvalueAlgebra v)).map (rationalEigenvalueAlgebra v).val).isAlgebraic
  let f : rationalEigenvalueAlgebra v →+ Mf.toSubfield := ⟨⟨fun x => ⟨x.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
  exact ⟨Mf.toSubfield, Module.Finite.of_surjective f.toRatLinearMap (fun y => ⟨⟨y.1, y.2⟩, rfl⟩),
    fun x => hlam x⟩
end
end TraceSeparation
theorem x5 : X5 := by
  intro Γ _ Δ K y h hy h0
  exact ⟨TraceSeparation.x5a h hy h0, fun _ τ lam hτ he => TraceSeparation.x5b h hy h0 τ lam hτ he⟩
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField Matrix Classical
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open UnitarySimilitudeShimura (KOs SplitE Far Over HasFrobeniusCharpoly CrisBox)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.GoodRepresentationPatching

lemma cPl_ne {d : CMQuaternionData} {w : Pl d.K} (h : SplitE d.E₀ w) : conjPlace d.K w ≠ w := by
  obtain ⟨x, h1, -, h2⟩ := h
  exact fun e => h2 (by rw [e]; exact h1)

def GoodRep {l : ℕ} [Fact l.Prime] (d : CMQuaternionData) (ι : Ql l ≃+* ℂ) (α : Pl d.K → Fin 2 → ℂ) (w₀ : Pl d.K)
    (r : Rep 2 (Ol l)) (R : Finset (Pl d.K)) : Prop :=
  IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧ w₀ ∉ R ∧
    ∀ w ∉ R, ∀ v : Over d.K w, SplitE d.E₀ w → ((l : Zb) ∈ v.P → CrisBox 1 d.K v.P r) ∧
      ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α w a))))

lemma ex_place (d : CMQuaternionData) (U : Subgroup d.Γ) (s : Pl d.K) (kit : AdelicUnitaryGroupFacts d) (oc : d.IsOpenCompactLevel U) (hS : UnitarySimilitudeShimura.ESplit) :
    ∃ w₀ i₀, SplitE d.E₀ w₀ ∧ Far {s} w₀ ∧ d.At U i₀ (KOs w₀ 2) := by
  obtain ⟨p₀, hp₀, hp₀s⟩ := UnitarySimilitudeShimura.E.ex_prime s
  have hf := Filter.eventually_cofinite.1 (kit.good U oc)
  obtain ⟨w, hw, hsp, hp⟩ := hS d.K d.E₀ d.base hf.toFinset {p₀} (by simpa using hp₀)
  have hg : ∀ i, conjPlace d.K w ≠ w → QuaternionJacquetLanglands.IsSplitPlaceEmbedding d.C w i → d.At U i (KOs w 2) := by
    by_contra h
    exact hw (hf.mem_toFinset.2 h)
  obtain ⟨i, hi, -⟩ := kit.inc w (cPl_ne hsp)
  exact ⟨w, i, hsp, UnitarySimilitudeShimura.E.far_of (Finset.mem_singleton_self s) hp₀ hp₀s (hp p₀ (Finset.mem_singleton_self _)),
    hg i (cPl_ne hsp) hi⟩

theorem unify (d : CMQuaternionData) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (U : Subgroup d.Γ) (α : Pl d.K → Fin 2 → ℂ)
    (s : Pl d.K) (kit : AdelicUnitaryGroupFacts d) (oc : d.IsOpenCompactLevel U) (hI : UnitarySimilitudeShimura.IsoOfChebotarevBrauerNesbitt) (hC : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist) (hS : UnitarySimilitudeShimura.ESplit)
    (H : ∀ w₀ i₀, SplitE d.E₀ w₀ → Far {s} w₀ → d.At U i₀ (KOs w₀ 2) → ∃ r R, GoodRep d ι α w₀ r R) :
    ∃ r, d.IsAttachedAtGoodPlaces ι U α (Far {s}) r ∧ d.IsCrystallineAtGoodPlaces U (Far {s}) r := by
  obtain ⟨w₁, i₁, h1, h2, h3⟩ := ex_place d U s kit oc hS
  obtain ⟨r, R, g⟩ := H w₁ i₁ h1 h2 h3
  have main : ∀ w i (v : Over d.K w), SplitE d.E₀ w → d.At U i (KOs w 2) → Far {s} w →
      ((l : Zb) ∈ v.P → CrisBox 1 d.K v.P r) ∧
        ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι d.K v.P r (∏ a, (X - Polynomial.C (α w a)))) := by
    intro w i v hs hA hf
    obtain ⟨r', R', g'⟩ := H w i hs hf hA
    have iso : Iso (Gal d.K) (gen r') (gen r) := hI d.K d.E₀ 2 l ι r' r d.base g'.1 g.1 g'.2.1 g.2.1
      ⟨R ∪ R', fun u hu hsu v' hl => by
        simp only [Finset.mem_union, not_or] at hu
        exact ⟨_, ((g'.2.2.2 u hu.2 v' hsu).2 hl), ((g.2.2.2 u hu.1 v' hsu).2 hl)⟩⟩
    have b := g'.2.2.2 w g'.2.2.1 v hs
    exact ⟨fun hl => (hC l d.K v.P 2 1 r' r g'.1 g.1 (b.1 hl)).1 g.2.1 (UnitarySimilitudeShimura.E.tr_iso iso),
      fun hl => UnitarySimilitudeShimura.E.frobeniusCharpoly_of_iso iso (b.2 hl)⟩
  exact ⟨r, ⟨g.1, g.2.1, fun w i v hs hA hf hl => (main w i v hs hA hf).2 hl⟩,
    fun w i v hs hA hf hl => (main w i v hs hA hf).1 hl⟩

end HilbertGaloisRepresentation.GoodRepresentationPatching
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura (KOs SplitE Far Over GLw rt EigV qw)
open QuaternionJacquetLanglands (FormsOfLevel₃ IsSplitPlaceEmbedding pw)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace GoodRepresentationPatching

theorem iwahoriGL2_eq_iwahori_two {E : Type} [Field E] [NumberField E] (s : Pl E) : IwahoriGL2 s = AutomorphicRepresentationsGL.Iw s 2 := by
  unfold IwahoriGL2 AutomorphicRepresentationsGL.Iw
  congr 1
  ext g
  refine and_congr_right fun _ => ⟨fun h a b e => ?_, fun h => h 1 0 (by decide)⟩
  have h1 : a = 1 := by omega
  have h0 : b = 0 := by omega
  subst h1 h0
  exact h

theorem ex_eta {E : Type} [Field E] [NumberField E] (s : Pl E) :
    ∃ η : GLw s 2, η.val = !![0, 1; (SymplecticTransfer.unif s : Ew E s), 0] := by
  have h := (SymplecticTransfer.unif s).ne_zero
  exact ⟨⟨!![0, 1; (SymplecticTransfer.unif s : Ew E s), 0], !![0, ((SymplecticTransfer.unif s : Ew E s))⁻¹; 1, 0],
    by simp [Matrix.one_fin_two, h], by simp [Matrix.one_fin_two, h]⟩, rfl⟩

theorem tr_sum {Γ Γ' H : Type} [Group Γ] [Group Γ'] [Group H] {Q : Type} [Finite Q] (i : H →* Γ) (i' : H →* Γ')
    {f : Γ → ℂ} {y : Γ' → ℂ} (g : Q → H)
    (hx : ∀ cf : H →₀ ℂ, (cf.sum fun h c => c • SymplecticTransfer.rt (i h) f) = 0 → (cf.sum fun h c => c • rt _ (i' h) y) = 0)
    (hs : ∑ᶠ k, SymplecticTransfer.rt (i (g k)) f = 0) : ∑ᶠ k, rt _ (i' (g k)) y = 0 := by
  have := Fintype.ofFinite Q
  have key : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : H → V) (S : Finset Q),
      ((∑ k ∈ S, Finsupp.single (g k) (1 : ℂ)).sum fun h c => c • T h) = ∑ k ∈ S, T (g k) := by
    intro V _ _ T S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' (by simp)
        (by intros; simp [add_smul]), ih]
      simp
  rw [finsum_eq_sum_of_fintype] at hs ⊢
  have h := hx (∑ k, Finsupp.single (g k) 1) (by rw [key]; exact hs)
  rwa [key] at h

variable {d : CMQuaternionData} {s : Pl d.K} {A : InvolutiveAlgebraData d s} (t : A.Tr)

theorem finrank_localAlgebra_eq_four (A : InvolutiveAlgebraData d s) : Module.finrank (Ew d.K s) (LocalAlgebraAt A.B s) = 2 ^ 2 := by
  rw [Module.finrank_baseChange, A.dat.dim]

theorem isCentral_localAlgebra₂ (A : InvolutiveAlgebraData d s) : Algebra.IsCentral (Ew d.K s) (LocalAlgebraAt A.B s) := by
  have := A.dat.central
  refine ⟨fun x hx => ?_⟩
  obtain ⟨a, e⟩ := DefiniteUnitaryGroup.exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
  exact ⟨a, e.symm⟩

theorem oc₁ {KH : Subgroup (H2 d s)} {K' : Subgroup (GLw s 2)} (o : IsOpen (KH : Set (H2 d s)))
    (c : IsCompact (KH : Set (H2 d s))) (o' : IsOpen (K' : Set (GLw s 2))) (c' : IsCompact (K' : Set (GLw s 2))) :
    IsOpen (t.K₁' KH K' : Set (G2 d)) ∧ IsCompact (t.K₁' KH K' : Set (G2 d)) := by
  refine ⟨(o.prod o').preimage t.cΓ.1, ?_⟩
  have e : (t.K₁' KH K' : Set (G2 d)) = t.eΓ.symm '' ((KH : Set (H2 d s)) ×ˢ (K' : Set (GLw s 2))) := by
    ext g
    constructor
    · intro h; exact ⟨t.eΓ g, h, by simp⟩
    · rintro ⟨x, h, rfl⟩
      show t.eΓ (t.eΓ.symm x) ∈ KH.prod K'
      simpa [Subgroup.mem_prod] using h
  rw [e]
  exact (c.prod c').image t.cΓ.2

end GoodRepresentationPatching

theorem galoisRepSteinbergPlace_of_nonvanishing (hK : HilbertGaloisRepresentation.A.AllAdelicUnitaryGroupFacts) (hK2 : SimilitudeGroupFactsForAll) (hAl : QuaternionAlgebraExists) (hTr : TrEx) (hP : PairSt) (hX : SimilitudeExtensionByZero) (hNV : NonvanishingSteinberg) (hG : G1w)
    (hI : UnitarySimilitudeShimura.IsoOfChebotarevBrauerNesbitt) (hC : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist) (hS : UnitarySimilitudeShimura.ESplit) : HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace := by
  intro d l _ ι s i U f α spl hAt hNew hE hGen
  have kit := hK d
  have similitudeGroupFactsForAll_of_hypotheses := hK2 d
  refine GoodRepresentationPatching.unify d ι U α s kit hE.oc hI hC hS fun w₀ i₀ h1 h2 h3 => ?_
  obtain ⟨A⟩ := hAl d s spl
  obtain ⟨t⟩ := hTr d s A spl similitudeGroupFactsForAll_of_hypotheses
  have : IsModuleTopology (Ew d.K s) (LocalAlgebraAt A.B s) := ⟨rfl⟩
  obtain ⟨KA, -, hpair⟩ := hP d.K s 2 (LocalAlgebraAt A.B s) two_pos (A.dat.div s (by simp)) (GoodRepresentationPatching.isCentral_localAlgebra₂ A) (GoodRepresentationPatching.finrank_localAlgebra_eq_four A) rfl
  have oK' := (hpair 0).oc'
  have hIw := GoodRepresentationPatching.iwahoriGL2_eq_iwahori_two s
  have hfix : ∀ h ∈ IwahoriGL2 s, SymplecticTransfer.rt (i h) f = f := fun h hh => funext fun x =>
    hE.mem.2 _ (hAt.2.2 h (hIw ▸ hh)) x
  have hfK : f ∈ FormsOfLevel₃ d.Δ ℂ (U ⊓ (pw d.C s).ker) := ⟨hE.mem.1, fun k hk x => hE.mem.2 k hk.1 x⟩
  obtain ⟨KH, y, oH, cH, g₀, yAF, yf, ycf, hiA, yE⟩ :=
    hX d s A t U (IwahoriGL2 s) i f w₀ i₀ kit similitudeGroupFactsForAll_of_hypotheses spl hE.oc oK'.1 oK'.2 hAt.1 h1 h2 h3 hfK hfix
  have ocK := GoodRepresentationPatching.oc₁ t oH cH oK'.1 oK'.2
  obtain ⟨p, hp, hps⟩ := UnitarySimilitudeShimura.E.ex_prime s
  have far_ne : w₀ ≠ s ∧ w₀ ≠ conjPlace d.K s := by
    obtain ⟨s', hs', hf⟩ := h2
    obtain rfl := Finset.mem_singleton.1 hs'
    exact ⟨fun e => hf p hp (by rw [e]; exact hps) hps,
      fun e => hf p hp (by rw [e]; exact (UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hps) hps⟩
  let Gs : Set (Pl d.K) := {w | w ≠ s ∧ w ≠ conjPlace d.K s ∧ SplitE d.E₀ w ∧ IsGoodSimilitudeLevel d (t.K₁' KH (IwahoriGL2 s)) w ∧
    ∀ iw, IsSplitPlaceEmbedding d.C w iw → d.At U iw (KOs w 2)}
  have hGs : IsGoodPlaceSet t KH (IwahoriGL2 s) Gs α := by
    refine ⟨oH, cH, ?_, fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun a b => ?_⟩⟩
    · filter_upwards [(similitudeGroupFactsForAll_of_hypotheses.fin _ ocK.1 ocK.2).2, kit.good U hE.oc, Filter.eventually_cofinite_ne s,
        Filter.eventually_cofinite_ne (conjPlace d.K s)] with w e1 e2 e3 e4 hw
      exact ⟨e3, e4, hw, e1 hw, fun iw hi => e2 iw (GoodRepresentationPatching.cPl_ne hw) hi⟩
    · obtain ⟨iw, hi, -⟩ := kit.inc w (GoodRepresentationPatching.cPl_ne hw.2.2.1)
      exact hGen w iw hw.2.2.1 (hw.2.2.2.2 iw hi) a b
  have hw₀ : w₀ ∈ Gs := by
    refine ⟨far_ne.1, far_ne.2, h1, g₀, fun iw hi => ?_⟩
    obtain ⟨ic, -, -, -, -, hu, -⟩ := kit.inc w₀ (GoodRepresentationPatching.cPl_ne h1)
    rw [(hu iw hi).trans (hu i₀ h3.1).symm]
    exact h3
  have hEA : EigAt t KH (IwahoriGL2 s) Gs α y := by
    refine ⟨yAF, fun e => hE.ne (funext fun u => ?_), fun w hw i' hi' => ?_⟩
    · rw [← yf u, e]; rfl
    · obtain ⟨iw, hi, -⟩ := kit.inc w (GoodRepresentationPatching.cPl_ne hw.2.2.1)
      obtain ⟨a, b⟩ := yE w iw (α w) hw.1 hw.2.1 hw.2.2.1 hi hw.2.2.2.1
      obtain ⟨i₂, -, -, -, -, hu⟩ := similitudeGroupFactsForAll_of_hypotheses.inc w (GoodRepresentationPatching.cPl_ne hw.2.2.1)
      rw [(hu i' hi').trans (hu _ a).symm]
      exact b (hE.eig w iw hw.2.2.1 (hw.2.2.2.2 iw hi))
  obtain ⟨η, hη⟩ := GoodRepresentationPatching.ex_eta s
  have fin : Finite (KOs s 2 ⧸ (AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2)) := by
    have hc : IsCompact (KOs s 2 : Set (GLw s 2)) := by rw [UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact
    have := isCompact_iff_compactSpace.1 hc
    have ho : IsOpen (AutomorphicRepresentationsGL.Iw s 2 : Set (GLw s 2)) := hIw ▸ oK'.1
    exact Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)
  have s1 : ∑ᶠ k : KOs s 2 ⧸ (IwahoriGL2 s).subgroupOf (KOs s 2), rt _ (t.iA' k.out.1) y = 0 := by
    rw [hIw]
    have n1 : ∑ᶠ k : KOs s 2 ⧸ (AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2), SymplecticTransfer.rt (i k.out.1) f = 0 := hNew.1
    exact GoodRepresentationPatching.tr_sum (Γ := d.Γ) (Γ' := G2 d) (H := GLw s 2) i t.iA' (fun k : KOs s 2 ⧸ (AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2) => k.out.1) ycf n1
  have s2 : ∑ᶠ k : KOs s 2 ⧸ (IwahoriGL2 s).subgroupOf (KOs s 2), rt _ (t.iA' (k.out.1 * η)) y = 0 := by
    rw [hIw]
    refine GoodRepresentationPatching.tr_sum (Γ := d.Γ) (Γ' := G2 d) (H := GLw s 2) i t.iA' (fun k : KOs s 2 ⧸ (AutomorphicRepresentationsGL.Iw s 2).subgroupOf (KOs s 2) => k.out.1 * η) ycf ?_
    have e : ∀ k : GLw s 2, SymplecticTransfer.rt (i (k * η)) f = SymplecticTransfer.rt (i k) (SymplecticTransfer.rt (i η) f) := fun k => funext fun x => by
      simp [SymplecticTransfer.rt, mul_assoc]
    simp only [e]
    exact hNew.2 η hη
  obtain ⟨y', lam, z, sy, ea⟩ := hNV d s A t KH Gs α y η kit similitudeGroupFactsForAll_of_hypotheses spl hη hGs hEA s1 s2
  obtain ⟨r, R, g1, g2, g3, g4⟩ := hG d s l ι A t KA _ _ (IwahoriGL2 s) (fSt s) z KH Gs α y' lam w₀ similitudeGroupFactsForAll_of_hypotheses spl (hpair z) hGs sy ea hw₀ h2
  exact ⟨r, R, g1, g2, g3, g4⟩

end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField IsDedekindDomain Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura (KOs SplitE Far Over GLw rt EigV qw hk HeckeIndicator₂)
open AutomorphicComparison (Rp)
open QuaternionJacquetLanglands (FormsOfLevel₃ IsSplitPlaceEmbedding pw)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TraceLevelChange
section gen
variable {G : Type} [Group G] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
abbrev Eqv (τ : Rp G) (R : G →* Module.End ℂ V) : Type := {j : τ.Y →ₗ[ℂ] V // ∀ g y, j (τ.π g y) = R g (j y)}

theorem sum_st {τ : Rp G} {R : G →* Module.End ℂ V} (s : Finset (Eqv τ R)) (g : G) {z : V}
    (hz : z ∈ ⨆ i ∈ s, LinearMap.range i.1) : R g z ∈ ⨆ i ∈ s, LinearMap.range i.1 := by
  have : ⨆ i ∈ s, LinearMap.range i.1 ≤ (⨆ i ∈ s, LinearMap.range i.1).comap (R g) := iSup₂_le fun i hi => by
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap, ← i.2]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨_, rfl⟩)
  exact this hz

theorem ex_j (R : G →* Module.End ℂ V) (τ : Rp G) (hτ : SymplecticTransfer.Irred τ.π) (Y : Submodule ℂ V)
    (hY : ∀ g, ∀ y ∈ Y, R g y ∈ Y) (s : Finset (Eqv τ R)) :
    ¬ Disjoint Y (⨆ i ∈ s, LinearMap.range i.1) → ∃ j : Eqv τ R, j.1 ≠ 0 ∧ ∀ y, j.1 y ∈ Y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro h
    by_cases hd : Disjoint Y (⨆ i ∈ s, LinearMap.range i.1)
    swap
    · exact ih hd
    have hst := sum_st s
    rw [Finset.iSup_insert, Submodule.disjoint_def] at h
    generalize (⨆ i ∈ s, LinearMap.range i.1) = Z at h hd hst
    push Not at h
    obtain ⟨f, hf, hf', f0⟩ := h
    obtain ⟨_, ⟨y, rfl⟩, z, hz, e⟩ := Submodule.mem_sup.1 hf'
    obtain ⟨Y', hle, hc⟩ := hd.exists_isCompl
    let p : V →ₗ[ℂ] V := Y'.subtype ∘ₗ Y'.projectionOnto Z hc
    have hp : ∀ u ∈ Y, ∀ v ∈ Z, p (u + v) = u := fun u hu v hv => by
      simp only [p, map_add, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_left hc ⟨u, hle hu⟩, Submodule.projectionOnto_apply_right hc ⟨v, hv⟩]
      simp
    have ey : a.1 y = f + -z := by rw [← e]; abel
    have top : (Y ⊔ Z).comap a.1 = ⊤ := (hτ.2 _ fun g x hx => by
      obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 hx
      rw [Submodule.mem_comap, a.2, ← e, map_add]
      exact Submodule.add_mem_sup (hY g u hu) (hst g hv)).resolve_left fun hb => by
        have : y ∈ (Y ⊔ Z).comap a.1 := by
          rw [Submodule.mem_comap, ey]; exact Submodule.add_mem_sup hf (Z.neg_mem hz)
        rw [hb, Submodule.mem_bot] at this
        rw [this, map_zero, zero_add] at e
        exact f0 (Submodule.disjoint_def.1 hd f hf (e ▸ hz))
    have dec : ∀ x, ∃ u ∈ Y, ∃ v ∈ Z, u + v = a.1 x := fun x =>
      Submodule.mem_sup.1 (show x ∈ (Y ⊔ Z).comap a.1 from top ▸ Submodule.mem_top)
    refine ⟨⟨p ∘ₗ a.1, fun g x => ?_⟩, fun h0 => f0 ?_, fun x => ?_⟩
    · obtain ⟨u, hu, v, hv, e⟩ := dec x
      simp only [LinearMap.comp_apply]
      rw [a.2, ← e, map_add (R g), hp _ (hY g u hu) _ (hst g hv), hp u hu v hv]
    · have := LinearMap.congr_fun h0 y
      rwa [LinearMap.comp_apply, ey, hp f hf _ (Z.neg_mem hz)] at this
    · obtain ⟨u, hu, v, hv, e⟩ := dec x
      simp only [LinearMap.comp_apply]
      rwa [← e, hp u hu v hv]

theorem ex_emb (R : G →* Module.End ℂ V) (τ : Rp G) (hτ : SymplecticTransfer.Irred τ.π) {f : V} (f0 : f ≠ 0)
    (hf : f ∈ Submodule.span ℂ {f | ∃ j : Eqv τ R, ∃ y, f = j.1 y}) : ∃ j : Eqv τ R, (∀ y, j.1 y = 0 → y = 0) ∧
      ∀ T : Module.End ℂ V, (∀ g, Commute T (R g)) → ∀ c : ℂ, T f = c • f → ∀ y, T (j.1 y) = c • j.1 y := by
  let Y : Submodule ℂ V :=
    { carrier := {v | ∀ T : Module.End ℂ V, (∀ g, Commute T (R g)) → ∀ c : ℂ, T f = c • f → T v = c • v}
      add_mem' := fun ha hb T h c e => by rw [map_add, ha T h c e, hb T h c e, smul_add]
      zero_mem' := fun T _ c _ => by simp
      smul_mem' := fun a v hv T h c e => by rw [map_smul, hv T h c e, smul_comm] }
  have hf' : f ∈ ⨆ i : Eqv τ R, LinearMap.range i.1 := by
    refine (Submodule.span_le.2 ?_) hf
    rintro _ ⟨j, y, rfl⟩
    exact Submodule.mem_iSup_of_mem j ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hf'
  obtain ⟨j, j0, hj⟩ := ex_j R τ hτ Y (fun g v hv T h c e => by
    rw [← Module.End.mul_apply, (h g).eq, Module.End.mul_apply, hv T h c e, map_smul]) s
    fun h => f0 (Submodule.disjoint_def.1 h f (fun _ _ _ e => e) hs)
  refine ⟨j, fun y hy => ?_, fun T h c e y => hj y T h c e⟩
  rcases hτ.2 (LinearMap.ker j.1) (fun g x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [j.2, hx, map_zero]) with h | h
  · exact (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_ker.2 hy)
  · exact (j0 (LinearMap.ker_eq_top.1 h)).elim

theorem map_hkc_of_equivariant {K : Subgroup G} {ρ : G →* Module.End ℂ V} {ρ' : G →* Module.End ℂ W} (j : V →ₗ[ℂ] W)
    (hj : ∀ g y, j (ρ g y) = ρ' g (j y)) {φ : G → ℂ} (h : IsComplexHeckeFunction K φ) (y : V) :
    j (complexHeckeOperator K ρ φ y) = complexHeckeOperator K ρ' φ (j y) := by
  have e : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (σ : G →* Module.End ℂ U),
      complexHeckeOperator K σ φ = ∑ δ ∈ h.2.toFinset, φ δ.out • σ δ.out := fun U _ _ σ =>
    finsum_eq_sum_of_support_subset _ fun δ hδ => by
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      exact fun h0 => hδ (by simp only [h0, zero_smul])
  simp [e, LinearMap.sum_apply, hj]

theorem commute_hk {K : Subgroup G} (ρ : G →* Module.End ℂ V) (φ : G → ℤ) {B : Module.End ℂ V}
    (hB : ∀ g, Commute (ρ g) B) : Commute (hk K ρ φ) B :=
  finsum_induction (fun D => Commute D B) (Commute.zero_left B) (fun _ _ => Commute.add_left)
    fun _ => (hB _).smul_left _
end gen

theorem ex_form {d : CMQuaternionData} (kit : AdelicUnitaryGroupFacts d) {x : Submodule ℂ (d.Γ → ℂ)} {s : Pl d.K} {i : GLw s 2 →* d.Γ}
    {σ : Rp (GLw s 2)} {U f α} (spl : SplitE d.E₀ s) (hi : IsSplitPlaceEmbedding d.C s i) (hσ : SymplecticTransfer.Irred σ.π) (hI : QuaternionJacquetLanglands.IsIsotypic₂ i x σ)
    (hx : f ∈ x) (hE : d.IsHeckeEigenform U f α) : ∃ j : Eqv σ (d.ρ i), (∀ y, j.1 y = 0 → y = 0) ∧ ∀ y,
      j.1 y ∈ FormsOfLevel₃ d.Δ ℂ (U ⊓ (pw d.C s).ker) ∧ ∀ w iw, w ≠ s → w ≠ conjPlace d.K s → SplitE d.E₀ w →
        d.At U iw (KOs w 2) → EigV w 2 (d.ρ iw) (j.1 y) (α w) := by
  obtain ⟨j, j0, hj⟩ := ex_emb (d.ρ i) σ hσ hE.ne (Submodule.span_mono (by
    rintro _ ⟨j, -, hj, y, rfl⟩
    exact ⟨⟨j, hj⟩, y, rfl⟩) (hI hx))
  refine ⟨j, j0, fun y => ⟨⟨fun γ hγ g => ?_, fun k hk g => ?_⟩, fun w iw h1 h2 hw hA => ?_⟩⟩
  · have := hj (LinearMap.funLeft ℂ ℂ (γ * ·)) (fun h => LinearMap.ext fun v => funext fun u => by
      simp [rt, LinearMap.funLeft, mul_assoc]) 1 (funext fun u => by simpa [LinearMap.funLeft] using hE.mem.1 γ hγ u) y
    simpa [LinearMap.funLeft] using congrFun this g
  · obtain ⟨i', -, -, -, cm, hu, -⟩ := kit.inc s (GoodRepresentationPatching.cPl_ne spl)
    obtain rfl := hu i hi
    have := hj (rt _ k) (fun h => ((cm h k hk.2).map (rt _)).symm) 1
      (funext fun u => by simpa [rt, LinearMap.funLeft] using hE.mem.2 k hk.1 u) y
    simpa [rt, LinearMap.funLeft] using congrFun this g
  · obtain ⟨i', -, -, -, cm, hu, -⟩ := kit.inc w (GoodRepresentationPatching.cPl_ne hw)
    obtain rfl := hu iw hA.1
    have c : ∀ k h, Commute (d.ρ iw k) (d.ρ i h) := fun k h => (cm k _ ((hi h).2 w h1 h2)).map (rt _)
    obtain ⟨e1, t, e2, e3⟩ := hE.eig w iw hw hA
    refine ⟨UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun k hk => ?_, t, fun n hn => hj _ (fun h => commute_hk _ _ (c · h)) _ (e2 n hn) y, e3⟩
    simpa using hj _ (c k) 1 (by simpa using UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 e1 k hk) y
end TraceLevelChange

theorem galoisRepSupercuspidalPlace_of_nonvanishing (hK : HilbertGaloisRepresentation.A.AllAdelicUnitaryGroupFacts) (hK2 : SimilitudeGroupFactsForAll) (hAl : QuaternionAlgebraExists) (hTr : TrEx) (hP : PairSc) (hX : SimilitudeExtensionByZero) (hNV : NonvanishingSupercuspidal) (hG : G1w)
    (hI : UnitarySimilitudeShimura.IsoOfChebotarevBrauerNesbitt) (hC : UnitarySimilitudeShimura.CrystallineSemisimplificationTwist) (hS : UnitarySimilitudeShimura.ESplit) : HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace := by
  intro d l _ ι x s i σ U f α _ spl hi hσ _ hIs hx hE hGen
  have kit := hK d
  have similitudeGroupFactsForAll_of_hypotheses := hK2 d
  refine GoodRepresentationPatching.unify d ι U α s kit hE.oc hI hC hS fun w₀ i₀ h1 h2 h3 => ?_
  obtain ⟨A⟩ := hAl d s spl
  obtain ⟨t⟩ := hTr d s A spl similitudeGroupFactsForAll_of_hypotheses
  have : IsModuleTopology (Ew d.K s) (LocalAlgebraAt A.B s) := ⟨rfl⟩
  obtain ⟨KA, φ, Ω, K', f', z, e, hpair, cen, e0, ⟨v, vfix, v0⟩, idem⟩ :=
    hP d.K s 2 (LocalAlgebraAt A.B s) two_pos (A.dat.div s (by simp)) (GoodRepresentationPatching.isCentral_localAlgebra₂ A) (GoodRepresentationPatching.finrank_localAlgebra_eq_four A) rfl σ hσ
  have oK' := hpair.oc'
  obtain ⟨j, j0, hj⟩ := TraceLevelChange.ex_form kit spl hi hσ.2.1.2 hIs hx hE
  have hfix : ∀ h ∈ K', SymplecticTransfer.rt (i h) (j.1 v) = j.1 v := fun h hh => (j.2 h v).symm.trans (congrArg j.1 (vfix h hh))
  obtain ⟨KH, y, oH, cH, g₀, yAF, yf, ycf, hiA, yE⟩ :=
    hX d s A t U K' i (j.1 v) w₀ i₀ kit similitudeGroupFactsForAll_of_hypotheses spl hE.oc oK'.1 oK'.2 hi h1 h2 h3 (hj v).1 hfix
  have ocK := GoodRepresentationPatching.oc₁ t oH cH oK'.1 oK'.2
  obtain ⟨p, hp, hps⟩ := UnitarySimilitudeShimura.E.ex_prime s
  have far_ne : w₀ ≠ s ∧ w₀ ≠ conjPlace d.K s := by
    obtain ⟨s', hs', hf⟩ := h2
    obtain rfl := Finset.mem_singleton.1 hs'
    exact ⟨fun e => hf p hp (by rw [e]; exact hps) hps,
      fun e => hf p hp (by rw [e]; exact (UnitarySimilitudeShimura.E.nat_mem_cPl _ _).2 hps) hps⟩
  let Gs : Set (Pl d.K) := {w | w ≠ s ∧ w ≠ conjPlace d.K s ∧ SplitE d.E₀ w ∧ IsGoodSimilitudeLevel d (t.K₁' KH K') w ∧
    ∀ iw, IsSplitPlaceEmbedding d.C w iw → d.At U iw (KOs w 2)}
  have hGs : IsGoodPlaceSet t KH K' Gs α := by
    refine ⟨oH, cH, ?_, fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun a b => ?_⟩⟩
    · filter_upwards [(similitudeGroupFactsForAll_of_hypotheses.fin _ ocK.1 ocK.2).2, kit.good U hE.oc, Filter.eventually_cofinite_ne s,
        Filter.eventually_cofinite_ne (conjPlace d.K s)] with w e1 e2 e3 e4 hw
      exact ⟨e3, e4, hw, e1 hw, fun iw hi => e2 iw (GoodRepresentationPatching.cPl_ne hw) hi⟩
    · obtain ⟨iw, hi, -⟩ := kit.inc w (GoodRepresentationPatching.cPl_ne hw.2.2.1)
      exact hGen w iw hw.2.2.1 (hw.2.2.2.2 iw hi) a b
  have hw₀ : w₀ ∈ Gs := by
    refine ⟨far_ne.1, far_ne.2, h1, g₀, fun iw hi => ?_⟩
    obtain ⟨ic, -, -, -, -, hu, -⟩ := kit.inc w₀ (GoodRepresentationPatching.cPl_ne h1)
    rw [(hu iw hi).trans (hu i₀ h3.1).symm]
    exact h3
  have nz : complexHeckeOperator K' ((rt _).comp t.iA') f' y ≠ 0 := fun h0 => v0 (j0 _ (by
    have a := TraceLevelChange.map_hkc_of_equivariant (ρ := (rt _).comp t.iA') (ρ' := d.ρ i) (LinearMap.funLeft ℂ ℂ (jU d)) (fun g u =>
      funext fun b => by simp [rt, LinearMap.funLeft, hiA]) hpair.hf' y
    rw [h0, map_zero, show LinearMap.funLeft ℂ ℂ (jU d) y = j.1 v from funext yf] at a
    rw [TraceLevelChange.map_hkc_of_equivariant (ρ := σ.π) j.1 j.2 hpair.hf', ← a]))
  have hEA : EigAt t KH K' Gs α y := by
    refine ⟨yAF, fun e => nz (by rw [e, map_zero]), fun w hw i' hi' => ?_⟩
    obtain ⟨iw, hi, -⟩ := kit.inc w (GoodRepresentationPatching.cPl_ne hw.2.2.1)
    obtain ⟨a, b⟩ := yE w iw (α w) hw.1 hw.2.1 hw.2.2.1 hi hw.2.2.2.1
    obtain ⟨i₂, -, -, -, -, hu⟩ := similitudeGroupFactsForAll_of_hypotheses.inc w (GoodRepresentationPatching.cPl_ne hw.2.2.1)
    rw [(hu i' hi').trans (hu _ a).symm]
    exact b ((hj v).2 w iw hw.1 hw.2.1 hw.2.2.1 (hw.2.2.2.2 iw hi))
  have hz : rt _ (t.iA' (scG s (SymplecticTransfer.unif s))) y = z • y := by
    have c : SymplecticTransfer.rt (i (scG s (SymplecticTransfer.unif s))) (j.1 v) = z • j.1 v := by
      refine (j.2 _ v).symm.trans ?_
      rw [show σ.π (scG s (SymplecticTransfer.unif s)) = z • 1 from cen]
      simp
    have c1 : SymplecticTransfer.rt (i 1) (j.1 v) = j.1 v := hfix 1 K'.one_mem
    have h := ycf (Finsupp.single (scG s (SymplecticTransfer.unif s)) 1 + Finsupp.single 1 (-z)) (by
      rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), c, c1]
      simp)
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)] at h
    simpa [add_neg_eq_zero] using h
  obtain ⟨y', lam, sy, ea⟩ := hNV d s A t KH K' f' z e Gs α y similitudeGroupFactsForAll_of_hypotheses spl oK'.1 oK'.2 hpair.hf' e0 idem hGs hEA hz nz
  exact hG d s l ι A t KA _ _ K' f' z KH Gs α y' lam w₀ similitudeGroupFactsForAll_of_hypotheses spl hpair hGs sy ea hw₀ h2

end HilbertGaloisRepresentation
end
end
