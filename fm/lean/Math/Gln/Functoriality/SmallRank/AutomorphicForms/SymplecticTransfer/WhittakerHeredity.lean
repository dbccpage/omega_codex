import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.LeviGelfandKazhdan
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.BlockEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.Exponents.Symplectic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RodierWhittakerHeredity
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan Jac FourierJacobiUniqueness
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem exists_w {μ : SymplecticIndex₂ n → ℤ} (hf : ∀ a, μ a.swap = -μ a) (an : ∀ a b, ρ n a ≤ ρ n b → μ b ≤ μ a) :
    ∃ (w : Sp n (Fv F v)) (ω : Equiv.Perm (SymplecticIndex₂ n)), (∀ a, Sg w a (ω a)) ∧
      (∀ a b, ρ n (ω a) ≤ ρ n (ω b) → μ a ≤ μ b) ∧ ∀ a, μ a = 0 → ω a = a ∧ w.val a a = 1 := by
  obtain ⟨ω, h, sw⟩ := exists_sorting_perm_comm_swap μ hf
  have mo : ∀ a b, ρ n (ω a) ≤ ρ n (ω b) → μ a ≤ μ b := fun a b e =>
    not_lt.1 fun c => not_lt.2 e ((h b a).2 (.inl c))
  have hb : ∀ a b, μ a = μ b → (ρ n (ω a) < ρ n (ω b) ↔ ρ n a < ρ n b) := fun a b e => by simp [h, e]
  have fω : ∀ a, μ (ω a) = -μ a := fun a => by
    have := congrFun (Tuple.unique_monotone (f := fun x => μ ((ρ n).symm x))
      (σ := (ρ n).symm.trans (ω.symm.trans (ρ n))) (τ := Fin.revPerm) (fun x y l => by
        obtain ⟨a, rfl⟩ := (ω.trans (ρ n)).surjective x
        obtain ⟨b, rfl⟩ := (ω.trans (ρ n)).surjective y
        simpa using mo a b l) fun x y l => by
        obtain ⟨a, rfl⟩ := (ρ n).surjective x
        obtain ⟨b, rfl⟩ := (ρ n).surjective y
        simpa [← ρ_swap, hf] using an a b l) (ρ n (ω a))
    simp [← ρ_swap, hf] at this; omega
  have cen : ∀ a, μ a = 0 → ω a = a := fun a e => by
    have m : StrictMono fun x : {x // μ ((ρ n).symm x) = 0} =>
        (⟨ρ n (ω ((ρ n).symm x.1)), by simp [fω, x.2]⟩ : {x // μ ((ρ n).symm x) = 0}) := fun x y l =>
      (hb _ _ (x.2.trans y.2.symm)).2 (by simpa using l)
    simpa using congrArg Subtype.val (le_antisymm (m.apply_le (x := ⟨ρ n a, by simpa using e⟩)) m.le_apply)
  obtain ⟨w, hw⟩ := exists_mon (v := v) ω sw (Sum.elim (fun _ => 1) fun i => sg _ (ω (.inl i))) (by
    rintro (a | a)
    · simpa [show sg (Fv F v) (.inl a : SymplecticIndex₂ n) = 1 from rfl] using WhittakerFunctionals.symplecticSign_mul_self₂ (v := v) (ω (.inl a))
    · rw [show ω (.inr a) = _ from sw (.inl a), GelfandKazhdan.symplecticSign_swap₂]
      simpa [show sg (Fv F v) (.inr a : SymplecticIndex₂ n) = -1 from rfl] using WhittakerFunctionals.symplecticSign_mul_self₂ (v := v) (ω (.inl a)))
  refine ⟨w, ω, fun a => (hw a).1, mo, fun a e => ⟨cen a e, ?_⟩⟩
  have := (hw a).2
  rw [cen a e] at this
  rcases a with a | a
  · exact this
  · rw [this, Sum.elim_inr, cen (.inl a) (by have := hf (.inl a); simp only [Sum.swap_inl] at this; omega)]; rfl
theorem her (hc : Continuous χ) (h1 : χ ≠ 1) {lam : Fin n → ℤ} {E : Representation ℂ (parabolicSp v lam) W}
    (hE : Smooth E) (hU : ∀ p : parabolicSp v lam, p.1 ∈ localUnipotentRadicalSp v lam → E p = 1)
    {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π) (T : V →ₗ[ℂ] (Sp n (Fv F v) → W))
    (inj : Function.Injective T) (t1 : ∀ y, FSmooth (T y)) (t2 : ∀ y (p : parabolicSp v lam) g, T y (p.1 * g) = E p (T y g))
    (t3 : ∀ g y, T (π g y) = rt g (T y)) {l : V →ₗ[ℂ] ℂ} (hl : ∀ u ∈ BorelUnipotentSp n v, ∀ y, l (π u y) = kS χ u * l y)
    (h0 : l ≠ 0) {w : Sp n (Fv F v)} {ω : Equiv.Perm (SymplecticIndex₂ n)} (hw : ∀ a, Sg w a (ω a))
    (mo : ∀ a b, ρ n (ω a) ≤ ρ n (ω b) → wtL lam a ≤ wtL lam b) :
    ∃ ℓ : W →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ r ∈ BorelUnipotentSp n v, ∀ h : w * r * w⁻¹ ∈ parabolicSp v lam, ∀ y, ℓ (E ⟨_, h⟩ y) = kS χ r * ℓ y := by
  have hμ := doubledWeight_swap lam
  have cV : IsClosed (BorelUnipotentSp n v : Set (Sp n (Fv F v))) := unipotentRadicalSp_closed _
  have ex := exh (φ := MonoidHom.id (Sp n (Fv F v))) IsClosedEmbedding.id (lB n)
  rw [show (localUnipotentRadicalSp v (lB n)).comap (MonoidHom.id _) = BorelUnipotentSp n v by rw [BorelUnipotentSp, ← weight_borelCocharacter]; rfl] at ex
  have hBig := big_of cV ex
  obtain ⟨κ, hκ, eκ⟩ : ∃ κ, Ch (BorelUnipotentSp n v) κ ∧ ∀ a ∈ BorelUnipotentSp n v, κ a = χ (genericCharacterArg 2⁻¹ a) := by
    obtain ⟨m, hm⟩ := exists_Kvc ((((char_lc hc).comp_continuous (continuous_genericCharacterArg 2⁻¹)).eventually_eq (1 : Sp n (Fv F v))))
    exact exists_smoothCharacter_extension _ (fun a ha b hb => by rw [genericCharacterArg_mul _ ha hb, AddChar.map_add_eq_mul, Circle.coe_mul])
      _ (Kvc_open m) fun a _ ha => by simpa using hm _ ha
  have kk : ∀ a ∈ BorelUnipotentSp n v, ∀ x y : ℂ, κ a * x = y ↔ x = kS χ a * y := fun a ha x y => by
    rw [eκ a ha, kS, eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero _)]
  obtain ⟨N, x, C, mw⟩ := exists_cells_parabolicSp (v := v) lam
  obtain ⟨j0, e0⟩ := C.cov w
  have cW : IsClosed ((BorelUnipotentSp n v ⊓ Pw (parabolicSp v lam) w : Subgroup _) : Set (Sp n (Fv F v))) :=
    cV.inter ((parabolicSp_closed lam).preimage (f := fun x => w * x * w⁻¹) (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hBig
  obtain ⟨ν₁, hν₁⟩ := exists_haarMeasure_of_closed_subgroup cW (hBig.sub cW inf_le_left)
  have S : Setup (parabolicSp v lam) (BorelUnipotentSp n v) ν ν₁ κ (Function.update x j0 w) j0 :=
    ⟨hBig, hν, by simpa using hν₁, hκ, parabolicSp_closed _, cV, C.congr fun j => by
      by_cases e : j = j0
      · subst e; simpa using e0
      · rw [Function.update_of_ne e]; exact self_mem_doubleCoset₂ _⟩
  have hb : ∀ j ≠ j0, Bad (BorelUnipotentSp n v) κ E (Function.update x j0 w j) := fun j hj => by
    rw [Function.update_of_ne hj]
    rcases good_bad h1 hμ hw mo (mw j) with h | ⟨r, hr, a, b⟩
    · refine (C.ne j j0 hj ?_).elim
      rw [← doubleCoset_eq_of_mem₂ e0]; exact mem_Z.2 ⟨_, mem_parabolicSp.2 h, 1, one_mem _, by simp⟩
    · exact ⟨r, hr, uSp_le _ (mem_uSp.2 a), hU _ (mem_uSp.2 a), by rw [eκ r hr]; simpa [Circle.coe_eq_one] using b⟩
  have ri : IsRightInvariantSpace (compactInductionSubmodule E Set.univ) := fun g f hf => rt_mem_compactInductionSubmodule hf fun _ _ => trivial
  have tm : ∀ y, T y ∈ compactInductionSubmodule E Set.univ := fun y => ⟨t1 y, t2 y, ⟨Kv n v, isCompact_integralSp, fun g _ => by
    obtain ⟨p, a, k, b, rfl⟩ := iwasawa_decomposition_parabolicSp₂ lam g
    exact Set.mul_mem_mul a b⟩, fun _ _ => trivial⟩
  obtain ⟨Λ, a, b⟩ := exists_twisted_functional_extension (fun S hS => ex S S.finite_toSet.isCompact hS) ⟨hκ.lc, hκ.mul, hκ.one⟩ hs
    (rep_smooth ri fun f hf => hf.1) (T.codRestrict _ tm) (fun a b e => inj (congrArg Subtype.val e))
    (fun g y => Subtype.ext (t3 g y)) fun u hu y => (kk u hu _ _).2 (hl u hu y)
  obtain ⟨L, rfl⟩ := LinearMap.exists_extend Λ
  by_contra z
  refine h0 (LinearMap.ext fun y => ?_)
  have := S.uniq hb hE (lam := 0) (fun ℓ k => ⟨0, by_contra fun c => z ⟨ℓ, by simpa using c, fun r hr h y => by
      rw [Function.update_self] at k; exact (kk r hr _ _).1 (k r hr h y)⟩⟩) (tm y)
    ((ev_mem hBig (one_mem _)).mono fun _ _ _ => by simp [WhittakerFunctionals.TwistedAverage])
  rw [← b]
  exact (Submodule.span_le (p := LinearMap.ker L)).2 (by
    rintro _ ⟨u, hu, f, hf, rfl⟩; simp [show κ u * L (rt u f) = L f from a u hu ⟨f, hf⟩]) this
end LocalHarmonicAnalysis.RodierWhittakerHeredity
end
end
section
open NumberField Matrix Function
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {lam lam' : Fin n → ℤ} {γ : ℤ → ℤ} {c : ℤ}
  {p : Sp n (Fv F v)}
theorem mem_positiveWeightValues : c ∈ positiveWeightValues lam ↔ (∃ a, lam a = c) ∧ 0 < c := by simp [positiveWeightValues]
def sb (lam : Fin n → ℤ) (c : ℤ) (p : Sp n (Fv F v)) : Matrix (Blk lam c) (Blk lam c) (Fv F v) :=
  p.val.submatrix (fun i => .inl i.1) fun i => .inl i.1
theorem lev_blk (h : ∀ a, 0 ≤ lam a) (hc : 0 < c) : Lev lam c fun i : Blk lam c => Sum.inl i.1 :=
  ⟨fun _ _ e => Subtype.ext (Sum.inl_injective e), fun a => by
    rcases a with a | a
    · simp [wtL]
    · have := h a; simp [wtL]; omega⟩
theorem blkAb_eq (h : ∀ a, 0 ≤ lam a) (hc : 0 < c) : blkAb v lam c p = ‖(sb lam c p).det‖ := by
  let e : Blk lam c ≃ {a // wtL lam a = c} := Equiv.ofBijective (fun i => ⟨.inl i.1, i.2⟩)
    ⟨fun _ _ e => Subtype.ext (Sum.inl_injective (congrArg (·.1) e)), fun a => by
      obtain ⟨i, e⟩ := ((lev_blk h hc).2 a.1).1 a.2
      exact ⟨i, Subtype.ext e⟩⟩
  rw [blkAb, ← det_submatrix_equiv_self e]; rfl
def bl (lam : Fin n → ℤ) (p : Sp n (Fv F v)) (c : ℤ) : GLv (Blk lam c) v :=
  if h : IsUnit (sb lam c p) then h.unit else 1
theorem parabolicBlockComponent_val (h : ∀ a, 0 ≤ lam a) (hc : 0 < c) (hp : p ∈ parabolicSp v lam) : (bl lam p c).val = sb lam c p := by
  rw [bl, dif_pos (show IsUnit (sb lam c p) from IsUnit.of_mul_eq_one _ ((lev_blk h hc).inv hp))]; rfl
theorem blkAb_pos (h : ∀ a, 0 ≤ lam a) (hc : 0 < c) (hp : p ∈ parabolicSp v lam) : 0 < blkAb v lam c p := by
  rw [blkAb_eq h hc, ← parabolicBlockComponent_val h hc hp, norm_pos_iff]; exact ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
theorem blockAbsDet_leviProjection (hp : p ∈ parabolicSp v lam) : blkAb v lam c (pj lam p) = blkAb v lam c p := by
  unfold blkAb; congr 2; ext a b; simp [leviProjection_apply hp, a.2, b.2]
structure Ref (lam lam' : Fin n → ℤ) (γ : ℤ → ℤ) : Prop where
  p' : ∀ a, 0 ≤ lam' a
  m : Monotone γ
  z : γ 0 = 0
  e : ∀ a, lam a = γ (lam' a)
namespace Ref
variable (R : Ref lam lam' γ)
include R
theorem nn (a) : 0 ≤ lam a := by rw [R.e, ← R.z]; exact R.m (R.p' a)
theorem pos (h : 0 < γ c) : 0 < c := lt_of_not_ge fun e => by have := R.m e; rw [R.z] at this; omega
theorem wt {a b} (h : wtL lam' a ≤ wtL lam' b) : wtL lam a ≤ wtL lam b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] at h ⊢
  · rw [R.e, R.e]; exact R.m h
  · have := R.p' a; have := R.p' b
    rw [R.e, R.e, show lam' a = 0 by omega, show lam' b = 0 by omega, R.z]; rfl
  · have := R.nn a; have := R.nn b; omega
  · rw [R.e, R.e]; exact neg_le_neg (R.m (neg_le_neg_iff.1 h))
theorem par : parabolicSp v lam' ≤ parabolicSp v lam := fun _ h => mem_parabolicSp.2 fun a b e =>
  mem_parabolicSp.1 h a b (lt_of_not_ge fun c => e.not_ge (R.wt c))
theorem lev : leviSp v lam' ≤ leviSp v lam := fun _ h => mem_leviSp.2 fun a b e =>
  mem_leviSp.1 h a b fun c => e ((R.wt c.le).antisymm (R.wt c.ge))
theorem det (hc : 0 < c) (hp : p ∈ parabolicSp v lam') :
    blkAb v lam c p = ∏ c' ∈ (positiveWeightValues lam').filter (γ · = c), blkAb v lam' c' p := by
  have : (sb lam c p).BlockTriangular fun i => -lam' i.1 := fun i j h =>
    mem_parabolicSp.1 hp _ _ (neg_lt_neg_iff.1 h)
  rw [blkAb_eq R.nn hc, this.det, norm_prod]
  symm
  refine Finset.prod_nbij' Neg.neg Neg.neg (fun x hx => ?_) (fun x hx => ?_) (by simp) (by simp) fun x hx => ?_
  · obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
    obtain ⟨⟨a, rfl⟩, -⟩ := mem_positiveWeightValues.1 hx
    exact Finset.mem_image.2 ⟨⟨a, (R.e a).trans e⟩, Finset.mem_univ _, rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    have := (R.e a.1).symm.trans a.2
    rw [neg_neg]
    exact Finset.mem_filter.2 ⟨mem_positiveWeightValues.2 ⟨⟨_, rfl⟩, R.pos (hc.trans_eq this.symm)⟩, this⟩
  · obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
    let f : Blk lam' x ≃ {i : Blk lam c // -lam' i.1 = -x} :=
      ⟨fun a => ⟨⟨a.1, by rw [R.e, a.2, e]⟩, congrArg _ a.2⟩, fun a => ⟨a.1.1, neg_injective a.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [blkAb_eq R.p' (mem_positiveWeightValues.1 hx).2, ← det_submatrix_equiv_self f]; rfl
theorem prod (hp : p ∈ parabolicSp v lam') (s : ℤ → ℝ) : ∏ c ∈ positiveWeightValues lam, blkAb v lam c p ^ s c =
    ∏ c ∈ positiveWeightValues lam', blkAb v lam' c p ^ if 0 < γ c then s (γ c) else 0 := by
  rw [Finset.prod_congr (s₁ := positiveWeightValues lam') (g := fun c => if 0 < γ c then blkAb v lam' c p ^ s (γ c) else 1) rfl
    fun c _ => by split_ifs <;> simp, ← Finset.prod_filter,
    ← Finset.prod_fiberwise_of_maps_to (s := (positiveWeightValues lam').filter (0 < γ ·)) (t := positiveWeightValues lam) (g := γ) fun x hx => ?_]
  · refine Finset.prod_congr rfl fun c hc => ?_
    rw [R.det (mem_positiveWeightValues.1 hc).2 hp, ← Real.finset_prod_rpow _ (blkAb v lam' · p) fun _ _ => norm_nonneg _, Finset.filter_filter]
    refine Finset.prod_congr (Finset.filter_congr fun x _ => ⟨fun e => ⟨e ▸ (mem_positiveWeightValues.1 hc).2, e⟩, (·.2)⟩)
      fun x hx => by rw [(Finset.mem_filter.1 hx).2.2]
  · obtain ⟨hx, e⟩ := Finset.mem_filter.1 hx
    obtain ⟨⟨a, rfl⟩, -⟩ := mem_positiveWeightValues.1 hx
    exact mem_positiveWeightValues.2 ⟨⟨a, R.e a⟩, e⟩
end Ref
def md (lam lam' : Fin n → ℤ) (γ : ℤ → ℤ) (p : Sp n (Fv F v)) : ℝ :=
  ∏ c ∈ positiveWeightValues lam', blkAb v lam' c p ^ (rhoL lam' c - if 0 < γ c then rhoL lam (γ c) else 0)
def Fr (γ : ℤ → ℤ) (Y : Rp (leviSp v lam)) (ω : Rp (leviSp v lam')) (q : Y.Y →ₗ[ℂ] ω.Y) : Prop :=
  (∀ y, (∀ l, q (Y.π l y) = 0) → y = 0) ∧ ∀ (l : leviSp v lam) (h : l.1 ∈ parabolicSp v lam') y,
    q (Y.π l y) = (md lam lam' γ l.1 : ℂ) • ω.π ⟨pj lam' l.1, leviProjection_mem_leviSp h⟩ (q y)
theorem fr_of {Y : Rp (leviSp v lam)} {ω : Rp (leviSp v lam')} : EmbedsInFunctionSpace (LeviUnitaryInduction lam γ ω) Y → ∃ q, Fr γ Y ω q :=
  fun ⟨T, a, b, c⟩ => by
  have k : ∀ l y, (LinearMap.proj 1 ∘ₗ T) (Y.π l y) = T y l := fun l y => by simp [c, rt]
  refine ⟨LinearMap.proj 1 ∘ₗ T, fun y h => a ((funext fun l => (k l y).symm.trans (h l)).trans (map_zero _).symm),
    fun l h y => ?_⟩
  have m := pj_mem_leviSp_of_mem_leviSp h l.2
  have := (b y).2 ⟨_, m⟩ ⟨_, mul_mem (inv_mem m) l.2⟩ 1 (leviProjection_mem_leviSp h) (pj_inv_mul_mem_uSp h)
  rw [show (⟨_, m⟩ * ⟨_, mul_mem (inv_mem m) l.2⟩ * 1 : leviSp v lam) = l from Subtype.ext (by simp)] at this
  rw [k, this]
  simp only [blockAbsDet_leviProjection h]; rfl
theorem stageS (R : Ref lam lam' γ) {Y : Rp (leviSp v lam)} {ω : LeviSquareIntegrable v lam'} {q} (h : Fr γ Y (sqL ω) q) (r : ℤ → ℝ)
    {ρ 𝒲 ψ} (w : HasWhittakerModel ψ ρ 𝒲) (e : EmbedsInFunctionSpace (SymplecticTwistedInduction Y r) ρ) :
    SubFn (NormalizedParabolicInduction v ω fun c => if 0 < γ c then r (γ c) else 0) 𝒲 := by
  obtain ⟨T, a, b, c⟩ := e
  obtain ⟨U, -, b', c'⟩ := w.2
  let S := q.compLeft _ ∘ₗ T
  have inj : Injective S := (injective_iff_map_eq_zero _).2 fun y hy => a (funext fun g => by
    refine (h.1 _ fun l => ?_).trans (by simp)
    have := (b y).2 l 1 (one_mem _) g
    have e : q (T y (l.1 * 1 * g)) = 0 := congrFun hy _
    rw [this, map_smul, smul_eq_zero] at e
    exact e.resolve_left (Complex.ofReal_ne_zero.2 (Finset.prod_pos fun c hc => Real.rpow_pos_of_pos
      (blkAb_pos R.nn (mem_positiveWeightValues.1 hc).2 (leviSp_le _ l.2)) _).ne'))
  obtain ⟨s, hs⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have hs : ∀ x, s (S x) = x := LinearMap.congr_fun hs
  have cS : ∀ g y, S (ρ.π g y) = rt g (S y) := fun g y => funext fun x => congrArg q (congrFun (c g y) x)
  refine ⟨LinearMap.range S, U ∘ₗ s, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨(b y).1.comp q, fun l u hu g => ?_⟩
    have hp : l.1 * u ∈ parabolicSp v lam' := mul_mem (leviSp_le _ l.2) (uSp_le _ hu)
    have h1 := R.par hp
    have h2 := pj_mem_parabolicSp_of_mem_parabolicSp h1 hp
    have h3 : pj lam' (pj lam (l.1 * u)) = l.1 := by
      rw [leviProjection_mul (leviSp_le _ (R.lev l.2)) (R.par (uSp_le _ hu)), pj_eq_self_of_mem_leviSp (R.lev l.2),
        leviProjection_mul (leviSp_le _ l.2) (uSp_le _ (pj_mem_uSp_of_mem_uSp (R.par (uSp_le _ hu)) hu)), pj_eq_self_of_mem_leviSp l.2,
        pj_eq_one_of_mem_uSp (pj_mem_uSp_of_mem_uSp (R.par (uSp_le _ hu)) hu), mul_one]
    have := (b y).2 ⟨_, leviProjection_mem_leviSp h1⟩ _ (pj_inv_mul_mem_uSp h1) g
    simp only [mul_inv_cancel_left] at this
    show q (T y _) = _ • ω.π l (q (T y g))
    rw [this, map_smul, h.2 _ h2, smul_smul, R.prod h2, md, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 2
    · refine Finset.prod_congr rfl fun c hc => ?_
      rw [← Real.rpow_add (blkAb_pos R.p' (mem_positiveWeightValues.1 hc).2 h2), ← blockAbsDet_leviProjection h2, h3]
      congr 1; unfold rhoL; beta_reduce; split_ifs <;> ring
    · exact congrArg _ (Subtype.ext h3)
  · rintro g _ ⟨y, rfl⟩; exact ⟨_, cS g y⟩
  · apply SetLike.coe_injective
    rw [← b']; ext W
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by simp [hs]⟩, by rintro ⟨y, rfl⟩; exact ⟨_, ⟨y, rfl⟩, by simp [hs]⟩⟩
  · rintro g _ ⟨y, rfl⟩; rw [← cS]; simp [hs, c']
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix Function PiTensorProduct
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4 Lt Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {lam lam' : Fin n → ℤ} {γ : ℤ → ℤ} {c : ℤ}
def eB (lam : Fin n → ℤ) (c : ℤ) : Blk lam c ↪ Fin n := Embedding.subtype _
def gB (a : GLv (Blk lam c) v) : GL (Fin n) (Fv F v) := Units.map (Lt.ext (eB lam c)) a
theorem gB_val_of_mem_block (a : GLv (Blk lam c) v) (i j : Blk lam c) : (gB a).val i.1 j.1 = a.val i j := blockExtension_apply_embedding (eB lam c) a.val i j
theorem gB_val_of_not_mem_block (a : GLv (Blk lam c) v) {i j} (h : lam i ≠ c ∨ lam j ≠ c) :
    (gB a).val i j = (1 : Matrix _ _ (Fv F v)) i j :=
  h.elim (fun h => ext_l _ _ (by rintro ⟨x, rfl⟩; exact h x.2) _) fun h => ext_r _ _ _ (by rintro ⟨x, rfl⟩; exact h x.2)
theorem blockInclusion_inv (a : GLv (Blk lam c) v) : (gB a)⁻¹ = gB a⁻¹ := (map_inv _ a).symm
theorem gB_val_eq_zero_of_rel {a : GLv (Blk lam c) v} {r : Fin n → Fin n → Prop} (ir : ∀ i, ¬ r i i)
    (h : ∀ i j : Blk lam c, r i.1 j.1 → a.val i j = 0) (i j) (e : r i j) : (gB a).val i j = 0 := by
  by_cases k : lam i = c ∧ lam j = c
  · exact (gB_val_of_mem_block a ⟨i, k.1⟩ ⟨j, k.2⟩).trans (h _ _ e)
  · rw [gB_val_of_not_mem_block a (not_and_or.1 k), one_apply_ne]; rintro rfl; exact ir _ e
theorem mS_gB_mem_leviSp (a : GLv (Blk lam c) v) : mS (gB a) ∈ leviSp v lam := mem_leviSp.2 fun x y h => by
  have k : ∀ (a : GLv (Blk lam c) v) i j, lam i ≠ lam j → (gB a).val i j = 0 := fun a =>
    gB_val_eq_zero_of_rel (by simp) fun i j e => absurd (i.2.trans j.2.symm) e
  rcases x with x | x <;> rcases y with y | y
  · exact k a x y h
  · rfl
  · rfl
  · show (gB a)⁻¹.val y x = 0
    rw [blockInclusion_inv]; exact k _ _ _ fun e => h (congrArg Neg.neg e.symm)
theorem mS_gB_val_of_not_mem_block (a : GLv (Blk lam c) v) {i j : Fin n} (x y : Fin n ⊕ Fin n) (hx : x = .inl i ∨ x = .inr i)
    (hy : y = .inl j ∨ y = .inr j) (h : lam i ≠ c) : (mS (gB a)).val x y = (1 : Matrix _ _ (Fv F v)) x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (gB_val_of_not_mem_block a (.inl h)).trans (by simp [one_apply])
  · simp [mS]
  · simp [mS]
  · show (gB a)⁻¹.val j i = _
    rw [blockInclusion_inv, gB_val_of_not_mem_block _ (.inr h)]; simp [one_apply, eq_comm]
namespace SymplecticLeviDatum
variable (D : SymplecticLeviDatum v n)
theorem blockInclusion_symplectic_part_eq_one {D' : SymplecticLeviDatum v n} (a : GLv (Blk D.lam c) v) (h : ∀ i, D'.lam i = 0 → D.lam i ≠ c) (x y) :
    (mS (gB a)).val (Sum.map D'.e D'.e x) (Sum.map D'.e D'.e y) = (1 : Sp D'.n0 (Fv F v)).val x y := by
  rw [mS_gB_val_of_not_mem_block a (i := D'.e (x.elim id id)) (j := D'.e (y.elim id id)) _ _ (by cases x <;> simp)
    (by cases y <;> simp) (h _ ((D'.he _).2 ⟨_, rfl⟩))]
  cases x <;> cases y <;> simp [one_apply]
theorem comp_blockInclusion_mulSingle (hc : 0 < c) (a : GLv (Blk D.lam c) v) : D.Comp (mS (gB a)) (Pi.mulSingle c a) 1 :=
  ⟨fun c' _ i j => by
    by_cases e : c' = c
    · subst e; rw [Pi.mulSingle_eq_same]; exact gB_val_of_mem_block a i j
    · rw [Pi.mulSingle_eq_of_ne e]
      exact (gB_val_of_not_mem_block a (.inl (i.2.trans_ne e))).trans (by simp [one_apply, Subtype.ext_iff]),
    D.blockInclusion_symplectic_part_eq_one a fun i e => by omega⟩
def ins (y₀ : ∀ c : positiveWeightValues D.lam, (D.δ c).Y) (w : D.σ.Y) (c : positiveWeightValues D.lam) : (D.δ c).Y →ₗ[ℂ] D.Y :=
  (TensorProduct.mk ℂ _ _).flip w ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap y₀ c
theorem ins_self_eq_tprod_tmul (y₀ w c) : D.ins y₀ w c (y₀ c) = tprod ℂ y₀ ⊗ₜ w := by simp [ins]
theorem act_mulSingle_ins (y₀ w) (c : positiveWeightValues D.lam) (a y) :
    D.act (Pi.mulSingle c.1 a) 1 (D.ins y₀ w c y) = D.ins y₀ w c ((D.δ c).π a y) := by
  simp only [act, ins, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, TensorProduct.map_tmul, map_tprod, map_one, Module.End.one_apply]
  congr 2; funext k
  by_cases e : k = c
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e, Pi.mulSingle_eq_of_ne fun h => e (Subtype.ext h), map_one]; rfl
theorem hasBlk {τ : LeviSquareIntegrable v D.lam} (h : D.IsLeviTensorProduct (sqL τ)) (hc : c ∈ positiveWeightValues D.lam) {δ} (g : δ.Good) (i : IsIsomorphicRep (D.δ c) δ) :
    HasBlk τ c δ := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨e, he⟩ := RIso.symm i
  choose y hy using fun c : positiveWeightValues D.lam => @exists_ne _ (D.gδ c c.2).2.1 0
  obtain ⟨w, hw⟩ := @exists_ne _ D.gσ.2.1 0
  refine ⟨g, E.symm.toLinearMap ∘ₗ D.ins y w ⟨c, hc⟩ ∘ₗ e.toLinearMap, fun z => ?_, fun a g l hl hg x => ?_⟩
  · have := LinearMap.congr_fun z (e.symm (y ⟨c, hc⟩))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply,
      LinearEquiv.map_eq_zero_iff] at this
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hw
    have := congrArg (cR l) ((D.ins_self_eq_tprod_tmul y w _).symm.trans this)
    rw [contractRight_tmul₂, hl, one_smul, map_zero] at this
    exact tprod_ne hy this
  · have : g = gB a := Units.ext (Matrix.ext fun i j => by
      rw [hg]; split_ifs with k
      · exact (gB_val_of_mem_block a ⟨i, k.1⟩ ⟨j, k.2⟩).symm
      · exact (gB_val_of_not_mem_block a (not_and_or.1 k)).symm)
    have := hE l _ _ (by rw [hl, this]; exact D.comp_blockInclusion_mulSingle (mem_positiveWeightValues.1 hc).2 a) (E.symm (D.ins y w ⟨c, hc⟩ (e x)))
    rw [E.apply_symm_apply, D.act_mulSingle_ins y w ⟨c, hc⟩, ← he] at this
    exact E.symm_apply_eq.2 this.symm
def Fr (D D' : SymplecticLeviDatum v n) (γ : ℤ → ℤ) (Ψ : D.Y →ₗ[ℂ] D'.Y) : Prop := (∃ y w, Ψ (tprod ℂ y ⊗ₜ w) ≠ 0) ∧
  ∀ p ∈ leviSp v D.lam, p ∈ parabolicSp v D'.lam → ∀ a h a' h', D.Comp p a h → D'.Comp p a' h' → ∀ t,
    Ψ (D.act a h t) = (md D.lam D'.lam γ p : ℂ) • D'.act a' h' (Ψ t)
theorem exists_Fr_of_isTen {D' : SymplecticLeviDatum v n} {Y ω q} (g : Y.Good) (h : D.IsLeviTensorProduct Y) (h' : D'.IsLeviTensorProduct ω) (f : Sp.Fr γ Y ω q) :
    ∃ Ψ, D.Fr D' γ Ψ := by
  obtain ⟨E, hE⟩ := h
  obtain ⟨E', hE'⟩ := h'
  refine ⟨E'.toLinearMap ∘ₗ q ∘ₗ E.symm.toLinearMap, ?_, fun p hp hp' a h a' h' k k' t => ?_⟩
  · by_contra! H
    have : E'.toLinearMap ∘ₗ q ∘ₗ E.symm.toLinearMap = 0 := by ext y w; exact H y w
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    exact hy (f.1 y fun l => by simpa using LinearMap.congr_fun this (E (Y.π l y)))
  · obtain ⟨t, rfl⟩ := E.surjective t
    rw [← hE ⟨p, hp⟩ a h k]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [f.2 _ hp', map_smul, hE' _ a' h' ⟨fun c hc i j => ?_, fun x y => ?_⟩]
    · rw [← k'.1 c hc, leviProjection_apply hp', if_pos (show wtL D'.lam (.inl i.1) = wtL D'.lam (.inl j.1) from i.2.trans j.2.symm)]
    · have : ∀ x, wtL D'.lam (Sum.map D'.e D'.e x) = 0 := fun x => by
        cases x <;> simp [wtL, (D'.he _).2 ⟨_, rfl⟩]
      rw [← k'.2, leviProjection_apply hp', if_pos ((this x).trans (this y).symm)]
theorem comp_parabolicBlockComponent {p} (hp : p ∈ parabolicSp v D.lam) {h} (k : ∀ x y, p.val (Sum.map D.e D.e x) (Sum.map D.e D.e y) = h.val x y) :
    D.Comp p (bl D.lam p) h := ⟨fun _ hc _ _ => by rw [parabolicBlockComponent_val D.pos (mem_positiveWeightValues.1 hc).2 hp]; rfl, k⟩
end SymplecticLeviDatum
theorem card_emb {κ : Type} [Fintype κ] (e : κ → Fin n) (he : Injective e) (Q : Fin n → Prop) [DecidablePred Q]
    (h : ∀ a, Q a → a ∈ Set.range e) : (Finset.univ.filter Q).card = (Finset.univ.filter fun b => Q (e b)).card :=
  (Finset.card_bij (fun b _ => e b) (by simp) (fun _ _ _ _ h => he h) fun a ha => by
    obtain ⟨b, rfl⟩ := h a (by simpa using ha); exact ⟨b, by simpa using ha, rfl⟩).symm
theorem gl_emb {D D' : SymplecticLeviDatum v n} (R : Ref D.lam D'.lam γ) {Ψ} (f : D.Fr D' γ Ψ) (hc : c ∈ positiveWeightValues D.lam) :
    ∃ (m : ℕ) (e : Fin m ≃ Blk D.lam c) (β : Blocks m) (s : Fin β.r ≃ (positiveWeightValues D'.lam).filter (γ · = c))
      (g : ∀ i, β.B i ≃ Blk D'.lam (s i)), Emb (ParabolicInducedSpace β (fun i => reidx (g i) (D'.δ (s i))) 0) (reidx e (D.δ c)) := by
  let S := (positiveWeightValues D'.lam).filter (γ · = c)
  have c0 := (mem_positiveWeightValues.1 hc).2
  let e := monoEquivOfFin (Blk D.lam c) rfl
  let o := S.orderIsoOfFin rfl
  have mem : ∀ a : Blk D.lam c, D'.lam a.1 ∈ S := fun a => by
    have := (R.e a.1).symm.trans a.2
    exact Finset.mem_filter.2 ⟨mem_positiveWeightValues.2 ⟨⟨_, rfl⟩, R.pos (c0.trans_eq this.symm)⟩, this⟩
  have mem' : ∀ (x : S) a, D'.lam a = x → D.lam a = c := fun x a h => by
    rw [R.e, h]; exact (Finset.mem_filter.1 x.2).2
  let β : Blocks _ := ⟨S.card, fun a => (o.symm ⟨_, mem (e a)⟩).rev,
    fun a b h => Fin.rev_le_rev.2 (o.symm.monotone (D'.anti (e.monotone h))), fun i => by
      obtain ⟨a, ha⟩ := (mem_positiveWeightValues.1 (Finset.mem_filter.1 (o i.rev).2).1).1
      exact ⟨e.symm ⟨a, mem' _ a ha⟩, by simp [ha]⟩⟩
  let s : Fin β.r ≃ S := Fin.revPerm.trans o.toEquiv
  have hs : ∀ a, (s (β.blk a)).1 = D'.lam (e a).1 := fun a => by simp [s, β]
  have lt : ∀ i j, i < j ↔ (s j).1 < (s i).1 := fun i j => by simp [s]
  let g : ∀ i, β.B i ≃ Blk D'.lam (s i) := fun i => ⟨fun a => ⟨(e a.1).1, by rw [← hs, a.2]⟩,
    fun a => ⟨e.symm ⟨a.1, mem' _ _ a.2⟩, s.injective (Subtype.ext (by rw [hs]; simpa using a.2))⟩,
    fun a => by simp, fun a => by simp⟩
  let σ : Fin β.r → positiveWeightValues D'.lam := fun i => ⟨s i, (Finset.mem_filter.1 (s i).2).1⟩
  obtain ⟨⟨y, w, h0⟩, f⟩ := f
  obtain ⟨κ, k0, hκ⟩ := contr σ (fun i j h => s.injective (Subtype.ext (congrArg (·.1) h))) h0
  obtain ⟨l0, l1⟩ := exists_contractRight_ne_zero k0
  refine ⟨_, e.toEquiv, β, s, g, (emb_fr (good_reidx _ (D.gδ c hc))).2 ⟨cR l0 ∘ₗ κ ∘ₗ Ψ ∘ₗ D.ins y w ⟨c, hc⟩,
    fun z => l1 (by rw [← D.ins_self_eq_tprod_tmul y w ⟨c, hc⟩]; exact LinearMap.congr_fun z _), fun l p x hp => ?_⟩⟩
  have z : ∀ {l : ∀ i, GLv (β.B i) v} {p}, β.HasLeviComponent l p → ∀ i j, D'.lam i < D'.lam j → (gB (rx e.toEquiv p)).val i j = 0 :=
    fun hp => gB_val_eq_zero_of_rel (by simp) fun i j h => hp.1 _ _ (by rw [lt, hs, hs]; simpa using h)
  have par : mS (gB (rx e.toEquiv p)) ∈ parabolicSp v D'.lam := mem_parabolicSp.2 fun x y h => by
    rcases x with x | x <;> rcases y with y | y
    · exact z hp x y h
    · rfl
    · rfl
    · show (gB _)⁻¹.val y x = 0
      rw [blockInclusion_inv, ← map_inv]; exact z hp.inv _ _ (neg_lt_neg_iff.1 h)
  have b1 : ∀ i ∉ Set.range σ, bl D'.lam (mS (gB (rx e.toEquiv p))) i.1 = 1 := fun i hi => Units.ext (by
    rw [parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 i.2).2 par]
    refine Matrix.ext fun a b => ?_
    refine (gB_val_of_not_mem_block (rx e.toEquiv p) (i := a.1) (j := b.1) (.inl fun h => hi ⟨s.symm ⟨_, mem ⟨_, h⟩⟩, Subtype.ext (by simpa [σ] using a.2)⟩)).trans ?_
    simp [one_apply, Subtype.ext_iff])
  have b2 : ∀ i, bl D'.lam (mS (gB (rx e.toEquiv p))) (σ i).1 = rx (g i) (l i) := fun i => Units.ext (by
    rw [parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 (σ i).2).2 par]
    refine Matrix.ext fun a b => ?_
    exact (gB_val_of_mem_block (rx e.toEquiv p) ⟨_, mem' _ _ a.2⟩ ⟨_, mem' _ _ b.2⟩).trans (hp.2 i ((g i).symm a) ((g i).symm b)))
  have := f _ (mS_gB_mem_leviSp _) par _ _ _ _ (D.comp_blockInclusion_mulSingle c0 _) (D'.comp_parabolicBlockComponent par (D.blockInclusion_symplectic_part_eq_one _ fun i h => by
    rw [R.e, h, R.z]; exact c0.ne)) (D.ins y w ⟨c, hc⟩ x)
  rw [D.act_mulSingle_ins y w ⟨c, hc⟩] at this
  show cR l0 (κ (Ψ (D.ins y w ⟨c, hc⟩ ((D.δ c).π (rx e.toEquiv p) x)))) =
    act β (fun i => reidx (g i) (D'.δ (s i))) 0 l (cR l0 (κ (Ψ (D.ins y w ⟨c, hc⟩ x))))
  rw [this, map_smul, map_smul, SymplecticLeviDatum.act,
    hκ _ _ fun i hi y => by rw [b1 i hi, map_one]; rfl, act, LinearMap.smul_apply]
  congr 1
  · rw [md, ← Finset.prod_coe_sort, Complex.ofReal_prod]
    refine (Fintype.prod_of_injective σ (fun i j h => s.injective (Subtype.ext (congrArg (·.1) h))) _ _
      (fun i hi => ?_) fun i => ?_).symm
    · rw [blkAb_eq D'.pos (mem_positiveWeightValues.1 i.2).2, ← parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 i.2).2 par, b1 i hi]; simp
    · have gc : γ (σ i).1 = c := (Finset.mem_filter.1 (s i).2).2
      rw [blkAb_eq D'.pos (mem_positiveWeightValues.1 (σ i).2).2, ← parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 (σ i).2).2 par, b2, det_reindexGL₂,
        Complex.ofReal_cpow (norm_nonneg _), gc, if_pos c0]
      congr 1
      have inj : Injective fun a => (e a).1 := fun a b h => e.injective (Subtype.ext h)
      have rg : ∀ a, D.lam a = c → a ∈ Set.range fun a => (e a).1 := fun a h => ⟨e.symm ⟨a, h⟩, by simp⟩
      have e1 := card_emb _ inj (fun a => D'.lam a = (σ i).1) fun a h => rg a (mem' _ a h)
      have e2 := card_emb _ inj (fun a => D.lam a = c) rg
      have e3 := card_emb _ inj (fun a => D'.lam a < (σ i).1 ∧ ¬ D.lam a < c) fun a h => rg a (le_antisymm
        (by rw [R.e, ← gc]; exact R.m h.1.le) (not_lt.1 h.2))
      have e4 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun a => D'.lam a < (σ i).1)
        (fun a => D.lam a < c)
      rw [Finset.filter_filter, Finset.filter_filter, e3, Finset.filter_congr (q := fun a => D.lam a < c)
        fun a _ => ⟨(·.2), fun h => ⟨lt_of_not_ge fun k => h.not_ge (by rw [R.e, ← gc]; exact R.m k), h⟩⟩,
        Finset.filter_congr (q := fun a => i < β.blk a) fun a _ => by simp [lt, hs, (e a).2, σ]] at e4
      have e5 : (Finset.univ.filter fun a => D.lam (e a).1 = c).card = (Finset.univ.filter fun a => i < β.blk a).card +
          (Finset.univ.filter fun a => D'.lam (e a).1 = (σ i).1).card + (Finset.univ.filter fun a => β.blk a < i).card := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib, lt, hs, (e _).2, σ]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> omega
      simp only [rhoL, Blocks.rho, ← e4, e1, e2, e5]
      push_cast; simp; ring
  · generalize κ (Ψ (D.ins y w ⟨c, hc⟩ x)) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp only [TensorProduct.map_tmul, contractRight_tmul₂, map_one, Module.End.one_apply, map_smul, b2]; rfl
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField Matrix Function PiTensorProduct
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer G1 G2 G4 Lt Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {γ : ℤ → ℤ} {c : ℤ}
def ee (e : Fin m ↪o Fin n) : Fin m ⊕ Fin m ↪ Fin n ⊕ Fin n := e.toEmbedding.sumMap e.toEmbedding
theorem J_inc {A : Type} [CommRing A] (e : Fin m ↪o Fin n) :
    J (Fin n) A * inc A (ee e) = inc A (ee e) * J (Fin m) A := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [mul_apply, inc, ee, J, one_apply, Fintype.sum_sum_type, eq_comm] <;>
    rw [Finset.sum_eq_single y (fun b _ h => by simp [h.symm]) (by simp)] <;> split_ifs <;> simp_all
theorem blockExtension_mem_symplectic {A : Type} [CommRing A] (e : Fin m ↪o Fin n) (h : Sp m A) : Lt.ext (ee e) h.val ∈ Sp n A := by
  rw [SymplecticGroup.mem_iff, ext_T]
  have k : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A, (inc A (ee e))ᵀ * (inc A (ee e) * M) = M :=
    fun M => by rw [← Matrix.mul_assoc, inc_inc, Matrix.one_mul]
  have k1 : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A,
      J (Fin n) A * (inc A (ee e) * M) = inc A (ee e) * (J (Fin m) A * M) :=
    fun M => by rw [← Matrix.mul_assoc, J_inc, Matrix.mul_assoc]
  have k2 : (inc A (ee e))ᵀ * J (Fin n) A = J (Fin m) A * (inc A (ee e))ᵀ := by
    have := congrArg transpose (J_inc (A := A) e)
    simpa [J_transpose] using this
  have k3 : ∀ M : Matrix (Fin m ⊕ Fin m) (Fin n ⊕ Fin n) A, h.val * (J (Fin m) A * (h.valᵀ * M)) = J (Fin m) A * M :=
    fun M => by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, SymplecticGroup.mem_iff.1 h.2]
  simp only [Lt.ext, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, k, k1, k2, k3, Matrix.one_mul, Matrix.mul_one]
  abel
def symplecticBlockEmbedding (e : Fin m ↪o Fin n) (h : Sp m (Fv F v)) : Sp n (Fv F v) := ⟨_, blockExtension_mem_symplectic e h⟩
theorem jSp_zero {e : Fin m ↪o Fin n} {h : Sp m (Fv F v)} {r : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop} (ir : ∀ i, ¬ r i i)
    (H : ∀ i j, r (ee e i) (ee e j) → h.val i j = 0) (i j) (k : r i j) : (symplecticBlockEmbedding e h).val i j = 0 := by
  have ne : i ≠ j := by rintro rfl; exact ir _ k
  by_cases a : i ∈ Set.range (ee e)
  · by_cases b : j ∈ Set.range (ee e)
    · obtain ⟨i, rfl⟩ := a; obtain ⟨j, rfl⟩ := b
      exact (blockExtension_apply_embedding _ _ _ _).trans (H _ _ k)
    · exact (ext_r _ _ _ b).trans (one_apply_ne ne)
  · exact (ext_l _ _ a _).trans (one_apply_ne ne)
theorem jSp_out {e : Fin m ↪o Fin n} (h : Sp m (Fv F v)) {i} (a : i ∉ Set.range e) (j) :
    (symplecticBlockEmbedding e h).val (.inl i) (.inl j) = (1 : Matrix _ _ (Fv F v)) i j :=
  (ext_l _ _ (by rintro ⟨x | x, k⟩ <;> simp [ee] at k; exact a ⟨x, k⟩) _).trans (by simp [one_apply])
theorem act_one (D : SymplecticLeviDatum v n) (h) : D.act 1 h = TensorProduct.map LinearMap.id (D.σ.π h) := by
  simp only [SymplecticLeviDatum.act, Pi.one_apply, map_one]
  exact congrArg (TensorProduct.map · _) PiTensorProduct.map_one
theorem symplectic_factor_embedsIn_induced {D D' : SymplecticLeviDatum v n} (R : Ref D.lam D'.lam γ) {Ψ} (f : D.Fr D' γ Ψ) :
    ∃ D₀ : SymplecticLeviDatum v D.n0, (IsSymplecticDiscreteSeries D'.σ → IsSymplecticDiscreteSeries D₀.σ) ∧ positiveWeightValues D₀.lam = (positiveWeightValues D'.lam).filter (γ · = 0) ∧
      (∀ c ∈ positiveWeightValues D₀.lam, ∃ g : Blk D₀.lam c ≃ Blk D'.lam c, D₀.δ c = reidx g (D'.δ c)) ∧ EmbedsInFunctionSpace (D₀.Ind 0) D.σ := by
  let μ := fun a => D'.lam (D.e a)
  have rg : ∀ a, γ (D'.lam a) = 0 ↔ a ∈ Set.range D.e := fun a => by rw [← R.e, D.he]
  choose e0 he0 using fun x => (rg (D'.e x)).1 (by rw [(D'.he _).2 ⟨_, rfl⟩, R.z])
  let b : ∀ c, Blk μ c ↪ Blk D'.lam c := fun c => ⟨fun a => ⟨D.e a.1, a.2⟩, fun _ _ h =>
    Subtype.ext (D.e.injective (congrArg (·.1) h))⟩
  let δ : ∀ c, Rp (GLv (Blk μ c) v) := fun c => ⟨(D'.δ c).Y, (D'.δ c).π.comp (Units.map (Lt.ext (b c)))⟩
  have ps : positiveWeightValues μ = (positiveWeightValues D'.lam).filter (γ · = 0) := Finset.ext fun c => by
    simp only [Finset.mem_filter, mem_positiveWeightValues]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨⟨⟨_, rfl⟩, h⟩, (rg _).2 ⟨a, rfl⟩⟩
    · rintro ⟨⟨⟨a, rfl⟩, h⟩, k⟩; obtain ⟨a, rfl⟩ := (rg a).1 k; exact ⟨⟨a, rfl⟩, h⟩
  have ps1 : ∀ c ∈ positiveWeightValues μ, c ∈ positiveWeightValues D'.lam ∧ γ c = 0 := fun c hc => by rwa [ps, Finset.mem_filter] at hc
  have rb : ∀ c ∈ positiveWeightValues μ, ∃ g : Blk μ c ≃ Blk D'.lam c, (∀ a, g a = b c a) ∧
      Units.map (Lt.ext (A := Fv F v) (b c)) = rx g := fun c hc => by
    let g := Equiv.ofBijective (b c) ⟨(b c).injective, fun a => by
      obtain ⟨x, hx⟩ := (rg a.1).1 (by rw [a.2, (ps1 c hc).2])
      exact ⟨⟨x, by simp only [μ, hx, a.2]⟩, Subtype.ext hx⟩⟩
    refine ⟨g, fun _ => rfl, MonoidHom.ext fun a => Units.ext (Matrix.ext fun i j => ?_)⟩
    obtain ⟨i, rfl⟩ := g.surjective i; obtain ⟨j, rfl⟩ := g.surjective j
    rw [reindexGL_val₅, g.symm_apply_apply, g.symm_apply_apply]; exact blockExtension_apply_embedding (b c) a.val i j
  have dδ : ∀ c ∈ positiveWeightValues μ, ∃ g : Blk μ c ≃ Blk D'.lam c, δ c = reidx g (D'.δ c) := fun c hc =>
    let ⟨g, _, h⟩ := rb c hc; ⟨g, by simp only [δ, h]; rfl⟩
  let D₀ : SymplecticLeviDatum v D.n0 := ⟨μ, fun a b h => D'.anti (D.e.monotone h), fun _ => D'.pos _, D'.n0,
    OrderEmbedding.ofStrictMono e0 fun x y h => D.e.lt_iff_lt.1 (by rw [he0, he0]; exact D'.e.strictMono h),
    fun a => (D'.he _).trans ⟨fun ⟨x, h⟩ => ⟨x, D.e.injective ((he0 x).trans h)⟩, fun ⟨x, h⟩ => ⟨x, h ▸ (he0 x).symm⟩⟩,
    δ, D'.σ, fun c hc => let ⟨g, h⟩ := dδ c hc; h ▸ good_reidx g (D'.gδ c (ps1 c hc).1), D'.gσ⟩
  let s : positiveWeightValues μ → positiveWeightValues D'.lam := fun c => ⟨c, (ps1 c c.2).1⟩
  have si : Injective s := fun _ _ h => Subtype.ext (congrArg (·.1) h)
  obtain ⟨⟨y, w, h0⟩, f⟩ := f
  obtain ⟨κ, k0, hκ⟩ := contr s si h0
  let q : D.σ.Y →ₗ[ℂ] D₀.Y := κ ∘ₗ Ψ ∘ₗ TensorProduct.mk ℂ _ _ (tprod ℂ y)
  have hq : ∀ p ∈ parabolicSp v μ, ∀ a h, D₀.Comp p a h → ∀ x, q (D.σ.π p x) =
      ((∏ c ∈ positiveWeightValues μ, ‖(a c).val.det‖ ^ ((0 : ℤ → ℝ) c + rhoL μ c) : ℝ) : ℂ) • D₀.act a h (q x) := fun p hp a h k x => by
    have w0 : ∀ x, wtL D.lam (ee D.e x) = 0 := fun x => by cases x <;> simp [ee, wtL, (D.he _).2 ⟨_, rfl⟩]
    have par : symplecticBlockEmbedding D.e p ∈ parabolicSp v D'.lam := mem_parabolicSp.2 (jSp_zero (by simp) fun i j k =>
      mem_parabolicSp.1 hp i j (by cases i <;> cases j <;> exact k))
    have b1 : ∀ i ∉ Set.range s, bl D'.lam (symplecticBlockEmbedding D.e p) i.1 = 1 := fun i hi => Units.ext (by
      rw [parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 i.2).2 par]
      refine Matrix.ext fun a b => ?_
      refine (jSp_out _ (fun ⟨x, hx⟩ => hi ⟨⟨i, mem_positiveWeightValues.2 ⟨⟨x, by simp only [μ, hx, a.2]⟩, (mem_positiveWeightValues.1 i.2).2⟩⟩, rfl⟩)
        _).trans ?_
      simp [one_apply, Subtype.ext_iff])
    have b2 : ∀ i, bl D'.lam (symplecticBlockEmbedding D.e p) (s i).1 = Units.map (Lt.ext (b i)) (a i) := fun i => Units.ext (by
      rw [parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 (s i).2).2 par]
      obtain ⟨g, hg, -⟩ := rb i i.2
      refine Matrix.ext fun x y => ?_
      obtain ⟨x, rfl⟩ := g.surjective x; obtain ⟨y, rfl⟩ := g.surjective y
      rw [hg, hg]
      exact ((blockExtension_apply_embedding (ee D.e) p.val (.inl x.1) (.inl y.1)).trans (k.1 i i.2 x y)).trans (blockExtension_apply_embedding (b i) _ x y).symm)
    have := f (symplecticBlockEmbedding D.e p) (mem_leviSp.2 (jSp_zero (by simp) fun i j k => absurd ((w0 i).trans (w0 j).symm) k)) par 1 p _ h
      ⟨fun c hc i j => (jSp_out _ (fun h => by have := (D.he _).2 h; have := i.2; have := (mem_positiveWeightValues.1 hc).2; omega)
        _).trans (by simp [one_apply, Subtype.ext_iff]), fun x y => blockExtension_apply_embedding (ee D.e) p.val x y⟩
      (D'.comp_parabolicBlockComponent par fun x y => by
        rw [← k.2, ← blockExtension_apply_embedding (ee D.e) p.val]
        cases x <;> cases y <;> simp [ee, D₀, he0, symplecticBlockEmbedding]) (tprod ℂ y ⊗ₜ x)
    rw [act_one, TensorProduct.map_tmul] at this
    show κ (Ψ (tprod ℂ y ⊗ₜ _)) = _ • D₀.act a h (κ (Ψ (tprod ℂ y ⊗ₜ _)))
    rw [show Ψ (tprod ℂ y ⊗ₜ D.σ.π p x) = _ from this, map_smul, SymplecticLeviDatum.act,
      hκ _ _ fun i hi y => by rw [b1 i hi, map_one]; rfl]
    simp only [b2]
    congr 2
    rw [md, ← Finset.prod_coe_sort, ← Finset.prod_coe_sort (positiveWeightValues μ)]
    refine (Fintype.prod_of_injective s si _ _ (fun i hi => ?_) fun i => ?_).symm
    · rw [blkAb_eq D'.pos (mem_positiveWeightValues.1 i.2).2, ← parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 i.2).2 par, b1 i hi]; simp
    · obtain ⟨g, -, hg⟩ := rb i i.2
      have gc : γ (s i).1 = 0 := (ps1 i i.2).2
      rw [blkAb_eq D'.pos (mem_positiveWeightValues.1 (s i).2).2, ← parabolicBlockComponent_val D'.pos (mem_positiveWeightValues.1 (s i).2).2 par, b2, hg, det_reindexGL₂, gc,
        if_neg (lt_irrefl _), rhoL, rhoL, card_emb _ D.e.injective (fun a => D'.lam a < (s i).1) fun a h =>
          (rg a).1 (le_antisymm (gc ▸ R.m h.le) (R.e a ▸ R.nn a)),
        card_emb _ D.e.injective (fun a => D'.lam a = (s i).1) fun a h => (rg a).1 (h ▸ gc)]
      simp [μ, s]
  refine ⟨D₀, id, ps, dδ, LinearMap.pi fun g => q ∘ₗ D.σ.π g, ?_, fun x => ⟨?_, fun p hp a h g k => ?_⟩,
    fun g x => funext fun g' => by simp [rt]⟩
  · rw [← LinearMap.ker_eq_bot]
    refine (D.gσ.2.2 _ fun g x hx => funext fun g' => ?_).resolve_right fun e => k0 ?_
    · simpa using congrFun hx (g' * g)
    · show q w = 0
      simpa using congrFun (e.ge (Submodule.mem_top (x := w))) 1
  · exact smooth_of_eventually_rightTranslate_eq (Filter.mem_of_superset ((D.gσ.1 x).mem_nhds (by simp)) fun j hj => funext fun g => by
      simp [rt, show D.σ.π j x = x from hj])
  · simpa using hq p hp a h k (D.σ.π g x)
end AutomorphicRepresentationsGL.Sp
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.RodierWhittakerHeredity
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan FourierJacobiUniqueness AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AutomorphicRepresentationsGL.Lt
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (D : SymplecticLeviDatum v n)
theorem lev_zero_symplectic_embedding : Lev D.lam 0 (ee D.e) := ⟨(ee D.e).injective, fun a => by
  rcases a with a | a <;> simp [wtL, ee, D.he]⟩
def hS : parabolicSp v D.lam →* Sp D.n0 (Fv F v) where
  toFun p := ⟨p.1.val.submatrix (ee D.e) (ee D.e), SymplecticGroup.mem_iff.2 (by
    have h := (lev_zero_symplectic_embedding D).inv p.2
    rw [show (p.1⁻¹).val.submatrix (ee D.e) (ee D.e) =
        -(J _ _ * (p.1.val.submatrix (ee D.e) (ee D.e))ᵀ * J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [ee, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * J (Fin D.n0) (Fv F v)) h)⟩
  map_one' := Subtype.ext (submatrix_one _ (ee D.e).injective)
  map_mul' p q := Subtype.ext ((lev_zero_symplectic_embedding D).mul p.2 q.2)
def bH (c : positiveWeightValues D.lam) : parabolicSp v D.lam →* GLv (Blk D.lam c) v := MonoidHom.mk' (fun p => bl D.lam p.1 c)
  fun p q => Units.ext (by
    have := (mem_positiveWeightValues.1 c.2).2
    rw [Units.val_mul, parabolicBlockComponent_val D.pos this (p * q).2, parabolicBlockComponent_val D.pos this p.2, parabolicBlockComponent_val D.pos this q.2]
    exact (lev_blk D.pos this).mul p.2 q.2)
theorem parabolicBlockHom_val (c p) : (bH D c p).val = sb D.lam c p.1 := parabolicBlockComponent_val D.pos (mem_positiveWeightValues.1 c.2).2 p.2
theorem continuous_bH (c) : Continuous (bH D c) := cont_gl
  (fun i j => by simp only [parabolicBlockHom_val]; exact (continuous_symplectic_entry _ _).comp continuous_subtype_val) fun i j => by
    simp only [← map_inv, parabolicBlockHom_val]; exact (continuous_symplectic_entry _ _).comp (continuous_subtype_val.comp continuous_inv)
def sc (r : ℤ → ℝ) (p : parabolicSp v D.lam) : ℝ := ∏ c : positiveWeightValues D.lam, ‖(bH D c p).val.det‖ ^ (r c + rhoL D.lam c)
def ParabolicInducingRep (r : ℤ → ℝ) : Representation ℂ (parabolicSp v D.lam) D.Y where
  toFun p := (sc D r p : ℂ) • TensorProduct.map (PiTensorProduct.map fun c : positiveWeightValues D.lam => (D.δ c).π (bH D c p)) (D.σ.π (hS D p))
  map_one' := by
    simp only [sc, map_one]
    rw [show (PiTensorProduct.map fun c : positiveWeightValues D.lam => (1 : Module.End ℂ (D.δ c).Y)) = 1 from PiTensorProduct.map_one,
      TensorProduct.map_one]; simp
  map_mul' p q := by
    simp only [sc, map_mul, Units.val_mul, det_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Finset.prod_mul_distrib, Complex.ofReal_mul, PiTensorProduct.map_mul, TensorProduct.map_mul, smul_mul_smul_comm]
theorem ED_eq_smul_tensor_map (r p) : ParabolicInducingRep D r p = (sc D r p : ℂ) •
    TensorProduct.map (PiTensorProduct.map fun c : positiveWeightValues D.lam => (D.δ c).π (bH D c p)) (D.σ.π (hS D p)) := rfl
theorem ED_eq_map_id_of_bH_eq_one (r p) (h : ∀ c, bH D c p = 1) : ParabolicInducingRep D r p = TensorProduct.map LinearMap.id (D.σ.π (hS D p)) := by
  simp only [ED_eq_smul_tensor_map, sc, h, map_one]
  rw [show (PiTensorProduct.map fun c : positiveWeightValues D.lam => (1 : Module.End ℂ (D.δ c).Y)) = 1 from PiTensorProduct.map_one]
  simp; rfl
theorem smooth_ED (r) : Smooth (ParabolicInducingRep D r) := Jac.smooth_iff.2 fun y => by
  have k : ∀ᶠ p in 𝓝 (1 : parabolicSp v D.lam), sc D r p = 1 := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (show ∀ᶠ g in 𝓝 (1 : parabolicSp v D.lam).1, g ∈ Kv n v from isOpen_Kv.mem_nhds (one_mem _))] with p hp
    refine Finset.prod_eq_one fun c _ => ?_
    have := ((lev_blk D.pos (mem_positiveWeightValues.1 c.2).2).ch 1).2 p.1 p.2 hp
    simp only [Complex.cpow_one, Complex.ofReal_eq_one] at this
    rw [parabolicBlockHom_val, show ‖(sb D.lam c p.1).det‖ = 1 from this, Real.one_rpow]
  have hc : Continuous (hS D) := continuous_symplectic_of_entries fun i j => (continuous_symplectic_entry (ee D.e i) (ee D.e j)).comp continuous_subtype_val
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => filter_upwards [ha, hb] with g h h'; rw [map_add, h, h']
  | tmul x z =>
    have : ∀ᶠ p in 𝓝 (1 : parabolicSp v D.lam), PiTensorProduct.map (fun c : positiveWeightValues D.lam => (D.δ c).π (bH D c p)) x = x := by
      induction x using PiTensorProduct.induction_on with
      | add a b ha hb => filter_upwards [ha, hb] with g h h'; rw [map_add, h, h']
      | smul_tprod a x =>
        filter_upwards [eventually_all.2 fun c => Jac.smooth_iff.1
          (Jac.smooth_comp (D.gδ c.1 c.2).1 _ (continuous_bH D c)) (x c)] with p hp
        rw [map_smul, PiTensorProduct.map_tprod]; exact congrArg (a • PiTensorProduct.tprod ℂ ·) (funext hp)
    filter_upwards [k, this, Jac.smooth_iff.1 (Jac.smooth_comp D.gσ.1 _ hc) z] with p a b c
    rw [ED_eq_smul_tensor_map, a, LinearMap.smul_apply, TensorProduct.map_tmul, b, show D.σ.π (hS D p) z = z from c]; simp
theorem ED_eq_one_of_mem_uSp (r) (p : parabolicSp v D.lam) (h : p.1 ∈ localUnipotentRadicalSp v D.lam) : ParabolicInducingRep D r p = 1 := by
  rw [ED_eq_map_id_of_bH_eq_one D r p fun c => Units.ext (by
    rw [parabolicBlockHom_val]; refine Matrix.ext fun i j => ?_
    exact (mem_uSp.1 h (.inl i) (.inl j) (by simp [wtL, i.2, j.2])).trans (by simp [one_apply, Subtype.ext_iff])),
    show hS D p = 1 from Subtype.ext (Matrix.ext fun i j => (mem_uSp.1 h _ _ (by
      rw [((lev_zero_symplectic_embedding D).2 _).2 ⟨i, rfl⟩, ((lev_zero_symplectic_embedding D).2 _).2 ⟨j, rfl⟩])).trans (by simp [one_apply])), map_one]
  exact TensorProduct.map_id
theorem e_next {i} (h : (D.e i : ℕ) + 1 < n) : ∃ k, (D.e k : ℕ) = D.e i + 1 ∧ i < k := by
  obtain ⟨k, hk⟩ := (D.he ⟨_, h⟩).1 (le_antisymm (((D.he _).2 ⟨i, rfl⟩) ▸ D.anti (by simp [Fin.le_def])) (D.pos _))
  exact ⟨k, by rw [hk], D.e.lt_iff_lt.1 (by rw [hk]; simp [Fin.lt_def])⟩
theorem e_cov (i j) : (D.e j : ℕ) = D.e i + 1 ↔ (j : ℕ) = i + 1 := by
  constructor
  · intro h
    have : i < j := D.e.lt_iff_lt.1 (by rw [Fin.lt_def]; omega)
    by_contra c
    have hj := j.2
    have a := D.e.strictMono (show i < ⟨i + 1, by omega⟩ by simp [Fin.lt_def])
    have b := D.e.strictMono (show ⟨i + 1, by omega⟩ < j by simp only [Fin.lt_def] at *; omega)
    simp only [Fin.lt_def] at a b; omega
  · intro h
    have a : (D.e i : ℕ) < D.e j := D.e.strictMono (show i < j by rw [Fin.lt_def]; omega)
    obtain ⟨k, b, c⟩ := e_next D (i := i) (by have := (D.e j).2; omega)
    have : (D.e j : ℕ) ≤ D.e k := D.e.monotone (show j ≤ k by simp only [Fin.lt_def, Fin.le_def] at *; omega)
    omega
theorem e_last (i) : (D.e i : ℕ) + 1 = n ↔ (i : ℕ) + 1 = D.n0 := by
  have := i.2; have := (D.e i).2
  constructor <;> intro h <;> by_contra c
  · have := (D.e ⟨i + 1, by omega⟩).2
    have := (e_cov D i ⟨i + 1, by omega⟩).2 rfl
    omega
  · obtain ⟨k, -, b⟩ := e_next D (i := i) (by omega)
    have := k.2; rw [Fin.lt_def] at b; omega
theorem sum_e {m : ℕ} (e : Fin m ↪o Fin n) (f : Fin n → Fin n → Fv F v)
    (h : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → f i j = 0) : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f (e i) (e j) :=
  (Fintype.sum_of_injective e e.injective _ _ (fun i hi => Finset.sum_eq_zero fun j _ => h i j (.inl hi)) fun i =>
    Fintype.sum_of_injective e e.injective _ _ (fun j hj => h _ j (.inr hj)) fun _ => rfl).symm
theorem jSp_o {m : ℕ} (e : Fin m ↪o Fin n) (h : Sp m (Fv F v)) {a b} (k : a ∉ Set.range (ee e) ∨ b ∉ Set.range (ee e)) :
    (symplecticBlockEmbedding e h).val a b = (1 : Matrix _ _ (Fv F v)) a b := k.elim (ext_l _ _ · _) (ext_r _ _ _)
theorem argN_symplecticBlockEmbedding (h : Sp D.n0 (Fv F v)) : genericCharacterArg 2⁻¹ (symplecticBlockEmbedding D.e h) = genericCharacterArg 2⁻¹ h := by
  have e : ∀ a b, (symplecticBlockEmbedding D.e h).val (ee D.e a) (ee D.e b) = h.val a b := blockExtension_apply_embedding _ _
  rw [genericArgument_eq_sum, genericArgument_eq_sum, sum_e D.e, sum_e D.e]
  · simp only [e_cov, e_last, ← e]; rfl
  · intro i j k; rw [jSp_o _ _ (by simpa [ee] using k)]; simp
  · intro i j k; rw [jSp_o _ _ (by simpa [ee] using k)]
    split_ifs with c
    · exact one_apply_ne (by rintro ⟨⟩; omega)
    · rfl
theorem jSp_N {m : ℕ} (e : Fin m ↪o Fin n) {h : Sp m (Fv F v)} (hh : h ∈ BorelUnipotentSp m v) : symplecticBlockEmbedding e h ∈ BorelUnipotentSp n v :=
  mem_borelUnipotentSp.2 fun a b l => by
    by_cases k : a ∉ Set.range (ee e) ∨ b ∉ Set.range (ee e)
    · exact jSp_o e h k
    · push Not at k
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := k
      refine (blockExtension_apply_embedding _ _ _ _).trans ((mem_borelUnipotentSp.1 hh a b ?_).trans (by simp [one_apply]))
      rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;> have := (e a).2 <;>
        have := (e b).2 <;> have : (e a : ℕ) ≤ e b ↔ (a : ℕ) ≤ b := e.le_iff_le <;>
        have : (e b : ℕ) ≤ e a ↔ (b : ℕ) ≤ a := e.le_iff_le <;>
        simp only [ee, Function.Embedding.coe_sumMap, Sum.map_inl, Sum.map_inr, Fin.le_def, ρ_l, ρ_r, RelEmbedding.coe_toEmbedding] at l ⊢ <;> omega
theorem exists_whittakerModel_of_whittaker_functional {σ : Rp (Sp n (Fv F v))} (g : σ.Good) {l : σ.Y →ₗ[ℂ] ℂ} (h0 : l ≠ 0)
    (hl : ∀ u ∈ BorelUnipotentSp n v, ∀ y, l (σ.π u y) = kS χ u * l y) : ∃ 𝒲, HasWhittakerModel χ σ 𝒲 := by
  let T : σ.Y →ₗ[ℂ] (Sp n (Fv F v) → ℂ) := LinearMap.pi fun g => l ∘ₗ σ.π g
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun y e => irr_zero g.2 h0 (congrFun e)
  have e : ∀ g y, T (σ.π g y) = rt g (T y) := fun g y => funext fun a => by simp [T, rt]
  have := g.2.1
  refine ⟨LinearMap.range T, ⟨⟨?_, ?_, ?_, fun A hA i => ?_, fun J hJ => ?_⟩, ?_⟩, T, inj, rfl, e⟩
  · rintro g _ ⟨y, rfl⟩; exact ⟨_, e g y⟩
  · intro z; rw [LinearMap.range_eq_bot] at z
    obtain ⟨y, hy⟩ := exists_ne (0 : σ.Y); exact hy (inj (by simp [z]))
  · rintro _ ⟨y, rfl⟩
    exact smooth_of_eventually_rightTranslate_eq ((Jac.smooth_iff.1 g.1 y).mono fun a h => by rw [← e, h])
  · have := Submodule.map_comap_eq_self hA
    refine (g.2.2 (A.comap T) fun a y hy => ?_).imp (fun k => ?_) fun k => ?_
    · rw [Submodule.mem_comap, e]; exact i a _ hy
    · rw [← this, k, Submodule.map_bot]
    · rw [← this, k, Submodule.map_top]
  · obtain ⟨W, a, b⟩ := (admissible_of_irreducible_symplectic v σ.π g.1 g.2).2 J hJ
    refine ⟨W.map T, inferInstance, ?_⟩
    rintro _ ⟨y, rfl⟩ h
    exact ⟨y, b y fun j hj => inj (by rw [e, h j hj]), rfl⟩
  · rintro _ ⟨y, rfl⟩ x hx a
    simpa [T, kS] using hl x hx (σ.π a y)
end LocalHarmonicAnalysis.RodierWhittakerHeredity
namespace LocalHarmonicAnalysis
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan FourierJacobiUniqueness AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AutomorphicRepresentationsGL.Lt RodierWhittakerHeredity
theorem rodierHeredity_holds : AutomorphicRepresentationsGL.Sp.RodierHeredity := by
  rintro F _ _ v n ψ D r ρ 𝒲 hc h1 ⟨⟨hW, wW⟩, T0, i0, r0, e0⟩ ⟨T, inj, tm, te⟩
  have m0 : ∀ y, T0 y ∈ 𝒲 := fun y => r0.le ⟨y, rfl⟩
  have hs : Smooth ρ.π := Jac.smooth_iff.2 fun y =>
    (show ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)), rt g (T0 y) = T0 y from (hW.2.2.1 _ (m0 y)).mem_nhds (by ext; simp [rt])).mono
      fun g h => i0 (by rw [e0, h])
  obtain ⟨w, ω, hw, mo, cen⟩ := exists_w (v := v) (doubledWeight_swap D.lam) fun a b l => by
    rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;> have := D.pos a <;>
      have := D.pos b <;> have := @D.anti a b <;> have := @D.anti b a <;>
      simp only [Fin.le_def, ρ_l, ρ_r, wtL, Sum.elim_inl, Sum.elim_inr] at * <;> omega
  obtain ⟨ℓ, l0, hℓ⟩ := her hc h1 (smooth_ED D r) (ED_eq_one_of_mem_uSp D r) hs T inj (fun y => (tm y).1) (fun y p g => by
      rw [(tm y).2 p.1 p.2 _ (hS D p) g (D.comp_parabolicBlockComponent p.2 fun x y => by cases x <;> cases y <;> rfl),
        ← Finset.prod_coe_sort]; rfl) te (l := LinearMap.proj 1 ∘ₗ T0)
    (fun u hu y => by simpa [e0, rt, kS] using wW _ (m0 y) u hu 1) (fun z => hW.2.1 (eq_bot_iff.2 fun f hf => by
      obtain ⟨y, rfl⟩ := r0.ge hf
      exact funext fun g => by simpa [e0, rt] using LinearMap.congr_fun z (ρ.π g y))) hw mo
  obtain ⟨x, hx⟩ : ∃ x, ℓ ∘ₗ TensorProduct.mk ℂ _ _ x ≠ 0 := by
    by_contra! c
    exact l0 (TensorProduct.ext' fun x y => LinearMap.congr_fun (c x) y)
  refine exists_whittakerModel_of_whittaker_functional D.gσ hx fun u hu y => ?_
  have z : ∀ a, wtL D.lam a = 0 ↔ a ∈ Set.range (ee D.e) := (lev_zero_symplectic_embedding D).2
  have o : ∀ a ∉ Set.range (ee D.e), ω a ∉ Set.range (ee D.e) := fun a h k =>
    h (ω.injective (cen _ ((z _).2 k)).1 ▸ k)
  have cj : w * symplecticBlockEmbedding D.e u * w⁻¹ = symplecticBlockEmbedding D.e u := Subtype.ext (Matrix.ext fun a b => by
    by_cases k : a ∉ Set.range (ee D.e) ∨ b ∉ Set.range (ee D.e)
    · rw [jSp_o _ _ k]; exact mon_one hw (jSp_o _ _ (k.imp (o a) (o b)))
    · push Not at k
      have a1 := cen a ((z a).2 k.1); have b1 := cen b ((z b).2 k.2)
      rw [monomial_conj_val hw, a1.1, b1.1, a1.2, b1.2]; simp)
  have par : symplecticBlockEmbedding D.e u ∈ parabolicSp v D.lam := mem_parabolicSp.2 (jSp_zero (by simp) fun i j k => by
    rw [(z _).2 ⟨i, rfl⟩, (z _).2 ⟨j, rfl⟩] at k; exact absurd k (lt_irrefl _))
  have := hℓ _ (jSp_N D.e hu) (cj.symm ▸ par) (x ⊗ₜ y)
  simp only [cj] at this
  rw [ED_eq_map_id_of_bH_eq_one D r _ fun c => Units.ext (by
    rw [parabolicBlockHom_val]; refine Matrix.ext fun i j => ?_
    exact (jSp_out (i := i.1) _ (fun h => by have := (D.he _).2 h; have := i.2; have := (mem_positiveWeightValues.1 c.2).2; omega) j.1).trans
      (by simp [one_apply, Subtype.ext_iff])),
    show hS D ⟨_, par⟩ = u from Subtype.ext (Matrix.ext (blockExtension_apply_embedding _ _)), kS, argN_symplecticBlockEmbedding] at this
  exact this
end LocalHarmonicAnalysis
end
end
