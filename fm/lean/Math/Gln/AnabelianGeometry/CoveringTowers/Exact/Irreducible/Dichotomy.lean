import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Constituent
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Operators
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Characters Filter Matrix Module

variable {p g n h : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

namespace Dichotomy

theorem exists_group (hV : IsOpen (V₀.ker : Set (derived Φ.kernel 1))) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ h)) :
    ∃ (P : Type) (_ : Group P) (π : P →* Matrix (Fin n) (Fin n) (PadicAlgCl p))
      (ι : derived Φ.kernel 1 →* P) (a : P), Finite P ∧ IsPGroup p P ∧ (∀ u, π (ι u) = V₀ u) ∧
      π a = ζ • 1 ∧ ∀ b, ∃ a u, ∃ k : PadicAlgCl p, π a = k • 1 ∧ a * ι u = b := by
  have := Subgroup.quotient_finite_of_isOpen _ hV
  let r := QuotientGroup.lift V₀.ker V₀ le_rfl
  refine ⟨rootsOfUnity (p ^ h) (PadicAlgCl p) × (derived Φ.kernel 1 ⧸ V₀.ker), inferInstance,
    { toFun a := a.1.1.1 • r a.2
      map_one' := by simp
      map_mul' a b := by rw [smul_mul_smul_comm, ← map_mul]; rfl },
    (MonoidHom.inr _ _).comp (QuotientGroup.mk' _), (hζ.toRootsOfUnity, 1), inferInstance, fun a => ?_,
    fun u => one_smul (PadicAlgCl p) (V₀ u), congrArg (ζ • ·) r.map_one,
    fun b => ⟨(b.1, 1), b.2.out, b.1.1.1, congrArg (b.1.1.1 • ·) r.map_one, by simp⟩⟩
  obtain ⟨k, hk⟩ := IsProP.isPGroup_quotient p V₀.ker hV a.2
  refine ⟨h + k, Prod.ext ?_ ?_⟩
  · rw [Prod.pow_fst, pow_add, pow_mul, show a.1 ^ p ^ h = 1 from Subtype.ext a.1.2, one_pow]
    rfl
  · rw [Prod.pow_snd, pow_add, pow_mul', hk, one_pow]
    rfl

variable {ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]} {D : RootTwist V₀ ψ h} {L W : Subgroup Φ.group}
  {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (h₁ : derived Φ.kernel 1 ≤ L)
  {h₂ : L ≤ derived Φ.kernel 1 ⊔ D.level} {η : Characters p L}
  (hσ : ∀ x, σ x = (D.root ^ p ^ h) ^ (η x).val • D.rep (Subgroup.inclusion h₂ x))

include hσ

theorem apply_inclusion (u : derived Φ.kernel 1) : σ (Subgroup.inclusion h₁ u) =
    D.root ^ (p ^ h * (restrict h₁ η u).val + ((ψ u).toAdd.toZModPow (h + 1)).val) • V₀ u := by
  rw [hσ, pow_add D.root, pow_mul, mul_smul, ← D.rep_derived]
  rfl

theorem exists_eq_pow_smul (x : L) : ∃ (m : ℕ) (u : _), σ x = D.root ^ m • V₀ u := by
  obtain ⟨u, hu, l, hl, e⟩ := Subgroup.mem_sup_of_normal_right.1 (h₂ x.2)
  rw [hσ, show Subgroup.inclusion h₂ x = Subgroup.inclusion le_sup_left ⟨u, hu⟩ *
    ⟨l, Subgroup.mem_sup_right hl⟩ from Subtype.ext e.symm, map_mul, D.rep_level ⟨l, _⟩ hl, mul_one,
    D.rep_derived, smul_smul, ← pow_mul, ← pow_add]
  exact ⟨_, _, rfl⟩

theorem adjoin_le_inducedAlgebra (hs : Setting ρ Φ) (hh : h ≠ 0) {S : Finset (DualModule Φ)}
    (hη : IsDeep Φ S L (restrict h₁ η)) [W.Normal] (hW : IsOpenIn W (derived Φ.kernel 1))
    (hV : ∀ u : derived Φ.kernel 1, u.1 ∈ W → V₀ u = 1) {P A : Type} [Group P] [AddCommGroup A]
    [Module ℤ_[p] A] {π : P →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (M : UniversalCocycle π σ A) {a : P}
    (ha : π a = D.root • 1) (hW₁ : IsOpenIn (D.level ⊓ derived Φ.kernel 1) (derived Φ.kernel 1))
    {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)}
    (hZ : IsStableSpace (magnusCentralizer D.level) σ Z) :
    Algebra.adjoin (ZMod p)
        (johnsonOperators Φ (magnusKernel Φ W ⊓ centralizerModulo Φ.kernel D.level) (reduction ψ) ∪
          johnsonOperators Φ (magnusKernel Φ (D.level ⊓ derived Φ.kernel 1)) (restrict h₁ η)) ≤
      inducedAlgebra (M.residualOperators (Z.comap (cocycleSpace σ).subtype)) (M.toClass h₁) := by
  have hω : IsPrimitiveRoot (D.root ^ p ^ h) p := D.isPrimitiveRoot.pow (NeZero.pos _) (pow_succ p h)
  have deep : D.IsDeepTwist S σ := ⟨h₁, h₂, η, hη, hσ⟩
  refine Algebra.adjoin_le ?_
  rintro _ (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · have hC : c ∈ magnusCentralizer D.level := ⟨magnusKernel_mono hW.le hc.1, hc.2⟩
    refine M.johnson_mem_inducedAlgebra h₁ hη.isOpenIn.le hZ hC (apply_conj_of_isDeepTwist deep hC)
      hs.ne_two hW hc.1 ha hω fun u hu => ⟨_, ?_, hV u hu ▸ apply_inclusion h₁ hσ u⟩
    rw [Nat.cast_add, natCast_val_toZModPow]
    simp [hh]
  · have hC : c ∈ magnusCentralizer D.level := ⟨magnusKernel_mono hW₁.le hc,
      centralizerModulo_mono le_rfl inf_le_left
        (magnusKernel_le_centralizerModulo (hW₁.isClosed (isClosed_derived_kernel Φ 1)) hc)⟩
    exact M.johnson_mem_inducedAlgebra h₁ hη.isOpenIn.le hZ hC (apply_conj_of_isDeepTwist deep hC)
      hs.ne_two hW₁ hc (a := a ^ p ^ h) (ξ := D.root ^ p ^ h) (j := 1)
      (by rw [map_pow, ha, smul_pow, one_pow]) (by rwa [pow_one]) fun u hu =>
        ⟨_, ZMod.natCast_zmod_val _, (hσ _).trans (congrArg _ (D.rep_level _ hu.1))⟩

end Dichotomy

open Dichotomy in
theorem dichotomyStep (hΦ : Setting ρ Φ) (hV : IsOpen (V₀.ker : Set (derived Φ.kernel 1)))
    (hs : Submodule.span (PadicAlgCl p) (Set.range V₀) = ⊤) : DichotomyStep V₀ := by
  have hW := (IsOpenIn.map_subtype hV).normalCore
  have good := eventually_cofinite.1 (operatorsStep hΦ _ hW)
  refine ⟨good.toFinset, fun ψ hψ => (eventually_ne_atTop 0).mono fun h hh D => ?_⟩
  let O : OpenSubgroup Φ.group := ⟨_, isOpen_centralizerModulo D.isOpenIn⟩
  have hW₁ : IsOpenIn (D.level ⊓ derived Φ.kernel 1) (derived Φ.kernel 1) := by
    obtain ⟨s, hs, h⟩ := D.isOpenIn.exists_nhds
    exact .of_nhds inf_le_right hs fun x hx hx' => ⟨h x hx (derived_kernel_le Φ 1 hx'), hx'⟩
  obtain ⟨b, S₀, S₁, hS₁⟩ := not_not.1 (mt good.mem_toFinset.2 (reduction_notMem hψ)) O _ hW₁
  obtain ⟨B, hB⟩ : ∃ B, S₀.card + b + 2 * g + 2 * g * (2 * g) ≤ B := ⟨_, le_rfl⟩
  obtain ⟨P, _, π, ι, a, _, hP, hι, ha, hgen⟩ := exists_group hV D.isPrimitiveRoot
  have hπ (m : ℕ) : π (a ^ m) = D.root ^ m • 1 := by rw [map_pow, ha, smul_pow, one_pow]
  have hπ' (m : ℕ) (u) : π (a ^ m * ι u) = D.root ^ m • V₀ u := by rw [map_mul, hπ, hι, smul_one_mul]
  choose! c hc hrank using (kernelStep hΦ O).1
  obtain ⟨S, hS, large⟩ := ((eventually_ge_atTop S₁).and <|
    ((finite_setOf_ker_le hV).inter_of_left {s | s ≠ 0}).eventually_all.2 fun s hs =>
      eventually_lt_finrank_map (hrank s hs.2) (2 * B)).exists
  refine ⟨2 * B * Nat.card P + 2 * B * n, S, fun L σ deep Z hZ => ?_⟩
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := id deep
  have := finite_fixedSpace h₁ hη.isOpenIn
  have := hη.isOpenIn.isTopologicallyFG (isClosed_derived_kernel Φ 0)
  have := finiteDimensional_cocycleSpace (one_le_two.trans hΦ.two_le) hη.isOpenIn σ
  obtain ⟨_, _, _, _, ⟨M⟩⟩ := exists_universalCocycle (π := π) (σ := σ) fun x =>
    have ⟨m, u, e⟩ := exists_eq_pow_smul hσ x
    ⟨_, (hπ' m u).trans e.symm⟩
  have fixed (y) : M.toClass h₁ y ∈ fixedSpace Φ L := restrict_mem_fixedSpace h₁ _
  obtain ⟨A, -, hA, hf⟩ := hS₁ L _ (hη.mono hS)
  obtain ⟨Y₀, Y₁, hY₀, hY₁, hF, hR⟩ := exists_rankOne
    (M.residualOperators (Z.comap (cocycleSpace σ).subtype)) (M.toClass h₁) fixed
    (M.finrank_ker_toClass_le h₁ hη.isOpenIn) hA hB fun f h₀ hfA => by
      obtain ⟨f', hf', e⟩ := hf f h₀ hfA
      obtain ⟨r, hr, e'⟩ := adjoin_le_inducedAlgebra h₁ hσ hΦ hh hη hW
        (fun u hu => (Subgroup.mem_map_iff_mem (K := V₀.ker) (Subgroup.subtype_injective _)).1
          (Subgroup.normalCore_le _ hu)) M ha hW₁ hZ hf'
      exact ⟨r, hr, fun y => (e' y).trans (e _ (fixed y))⟩
  obtain ⟨F, hF, e⟩ | e | ⟨hne, t, ht, hmul, hscalar, deform⟩ := M.trichotomy hP
    (top_unique (hs.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun u => ⟨_, hι u⟩))))
    (Z.comap (cocycleSpace σ).subtype) hY₀ hY₁ hR
  · exact .inl (M.isThin hZ.isCocycle (hF.trans le_self_add) e)
  · exact .inr (e.trans (add_le_add (Submodule.comapSubtypeEquivOfLe hZ.isCocycle).finrank_eq.le le_add_self))
  let f : derived Φ.kernel 1 →* Multiplicative (ZMod p) :=
    (MonoidHom.mk' (fun a => Multiplicative.ofAdd (t a)) hmul).comp ι
  have hf : V₀.ker ≤ f.ker := fun u hu => hscalar _ 1 (by rw [hι, one_smul]; exact hu)
  let s : DualModule Φ := .ofHom ⟨f, continuous_of_continuousAt_one f <|
    EventuallyEq.continuousAt (y := 1) (mem_of_superset (hV.mem_nhds V₀.ker.one_mem) hf)⟩
  have hst {a k} (e : π a = (k : PadicAlgCl p) • 1) (u) : t (a * ι u) = s u := by
    rw [hmul, hscalar a k e]
    exact zero_add _
  have hs₀ : s ≠ 0 := fun e => ht <| funext fun b => by
    obtain ⟨a, u, k, hk, rfl⟩ := hgen b
    exact (hst hk u).trans (DFunLike.congr_fun e u)
  have small : (Y₁.map (M.toClass h₁)).map (johnson (c s) s) ≤ Y₀.map (M.toClass h₁) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨y', hy', mem⟩ := deform y hy
    obtain ⟨T, hT, ℓ, hℓ, e⟩ := M.exists_toClass_eq_johnson h₁ hη.isOpenIn.le hZ (hc s hs₀)
      (apply_conj_of_isDeepTwist deep (hc s hs₀)) (hc s hs₀).1
      (fun u => ⟨_, (hπ' _ u).trans (apply_inclusion h₁ hσ u).symm, hst (hπ _) u⟩) hy'
    exact ⟨ℓ, mem T hT ℓ hℓ, e⟩
  have h₃ := (Submodule.finrank_mono small).trans ((Submodule.finrank_map_le _ _).trans hY₀)
  have h₄ := finrank_map_add_le (johnson (c s) s) (A := fixedSpace Φ L) (B := Y₁.map (M.toClass h₁))
    (Submodule.map_le_iff_le_comap.2 fun y _ => fixed y)
  have h₅ := large s ⟨fun u hu => hf hu, hs₀⟩ (fixedSpace Φ L) fun _ => hη.mem_fixedSpace_of_mem
  exfalso
  linarith! only [h₃, h₄, h₅, hF hne]

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
