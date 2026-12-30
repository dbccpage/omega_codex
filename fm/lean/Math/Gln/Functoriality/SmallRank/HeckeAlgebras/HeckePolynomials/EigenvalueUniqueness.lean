import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.FixedVectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Statements
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvalueUniqueness
open Hk LocalHeckeLift HS
variable {H L V : Type} [Group H] [Group L] [AddCommGroup V] [Module ℂ V]

theorem sp_fst_inl_prod_bot (K₀ : Subgroup H) : LocalHeckeLift.Sp (MonoidHom.fst H L) (MonoidHom.inl H L) (K₀.prod ⊥) K₀ where
  pa _ := rfl
  comm g δ h := by
    obtain ⟨d1, d2⟩ := δ
    have : d1 = 1 := h
    subst this
    exact Prod.ext (by simp) (by simp)
  aK g hg := ⟨hg, Subgroup.mem_bot.2 rfl⟩
  pK δ hδ := hδ.1

variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem uniq_prod {K₀ : Subgroup H} (hKo : IsOpen (K₀ : Set H)) (hKc : IsCompact (K₀ : Set H))
    {ρ : H × L →* Module.End ℂ V} {P : Submodule ℂ V} (hP : Irr ρ P) {ι : Type} {T : ι → H → ℤ}
    (hT : ∀ j, HFn K₀ (T j)) (hc : ∀ j D, HFn K₀ D → conv K₀ (T j) D = conv K₀ D (T j))
    {f f' : V} (hf : f ∈ P) (hf' : f' ∈ P) (h0 : f ≠ 0) (h0' : f' ≠ 0)
    (hx : ∀ c ∈ K₀, ρ (c, 1) f = f) (hx' : ∀ c ∈ K₀, ρ (c, 1) f' = f') {t t' : ι → ℂ}
    (e : ∀ j, hk K₀ (ρ.comp (MonoidHom.inl H L)) (T j) f = t j • f)
    (e' : ∀ j, hk K₀ (ρ.comp (MonoidHom.inl H L)) (T j) f' = t' j • f') : t = t' := by
  letI : TopologicalSpace L := ⊥
  haveI : DiscreteTopology L := ⟨rfl⟩
  have S := sp_fst_inl_prod_bot (L := L) K₀
  have fixi : ∀ x : V, (∀ c ∈ K₀, ρ (c, 1) x = x) → x ∈ subgroupFixedVectors (K₀.prod ⊥) ρ := fun x h =>
    mem_subgroupFixedVectors₂.2 fun a ha => by
      obtain ⟨a1, a2⟩ := a
      have h2 : a2 = 1 := Subgroup.mem_bot.1 ha.2
      subst h2
      exact h a1 ha.1
  have hset : ((K₀.prod ⊥ : Subgroup (H × L)) : Set (H × L)) = (K₀ : Set H) ×ˢ {1} := by
    ext ⟨a, b⟩
    simp [Subgroup.mem_prod]
  have hKo' : IsOpen ((K₀.prod ⊥ : Subgroup (H × L)) : Set (H × L)) := by
    rw [hset]; exact hKo.prod (isOpen_discrete _)
  have hKc' : IsCompact ((K₀.prod ⊥ : Subgroup (H × L)) : Set (H × L)) := by
    rw [hset]; exact hKc.prod isCompact_singleton
  let U : ι → H × L → ℤ := fun j => up (MonoidHom.fst H L) (MonoidHom.inl H L) (K₀.prod ⊥) (T j)
  let W : Submodule ℂ V :=
    { carrier := {x | x ∈ P ∧ x ∈ subgroupFixedVectors (K₀.prod ⊥) ρ ∧ ∀ j, hk (K₀.prod ⊥) ρ (U j) x = t j • x}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1, fun j => by
        rw [map_add, ha.2.2 j, hb.2.2 j, smul_add]⟩
      zero_mem' := ⟨zero_mem _, zero_mem _, fun j => by simp⟩
      smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, Submodule.smul_mem _ c hx.2.1, fun j => by
        rw [map_smul, hx.2.2 j, smul_comm]⟩ }
  have hfW : f ∈ W := ⟨hf, fixi f hx, fun j => by rw [S.heckeOperator_lift_eq (hT j) (fixi f hx)]; exact e j⟩
  have hle : W ≤ P ⊓ subgroupFixedVectors (K₀.prod ⊥) ρ := fun x hx => ⟨hx.1, hx.2.1⟩
  have hst : ∀ φ, HFn (K₀.prod ⊥) φ → ∀ x ∈ W, hk (K₀.prod ⊥) ρ φ x ∈ W := fun φ hφ x hx =>
    ⟨hk_mem hP.2.1 hφ hx.1, heckeOperator_mem_fixedVectors₃ hφ hx.2.1, fun j => by
      rw [S.heckeOperator_lift_comm (hT j) hφ (hc j) hx.2.1, hx.2.2 j, map_smul]⟩
  have hW := (simple hKo' hKc' hP hle hst).resolve_left fun h =>
    h0 ((Submodule.mem_bot ℂ).1 (h ▸ hfW))
  have hf'W : f' ∈ W := hW ▸ (⟨hf', fixi f' hx'⟩ : f' ∈ P ⊓ subgroupFixedVectors (K₀.prod ⊥) ρ)
  funext j
  have h1 := hf'W.2.2 j
  have h2 : hk (K₀.prod ⊥) ρ (U j) f' = t' j • f' := by
    rw [S.heckeOperator_lift_eq (hT j) (fixi f' hx')]; exact e' j
  rw [h1] at h2
  exact smul_left_injective ℂ h0' h2

theorem uniq_split {Γ : Type} [Group Γ] {p : Γ →* H} {a : H →* Γ} (pa : ∀ g, p (a g) = g)
    (comm : ∀ g δ, p δ = 1 → Commute (a g) δ) {K₀ : Subgroup H} (hKo : IsOpen (K₀ : Set H))
    (hKc : IsCompact (K₀ : Set H)) {ρ : Γ →* Module.End ℂ V} {P : Submodule ℂ V} (hP : Irr ρ P)
    {ι : Type} {T : ι → H → ℤ} (hT : ∀ j, HFn K₀ (T j))
    (hc : ∀ j D, HFn K₀ D → conv K₀ (T j) D = conv K₀ D (T j))
    {f f' : V} (hf : f ∈ P) (hf' : f' ∈ P) (h0 : f ≠ 0) (h0' : f' ≠ 0)
    (hx : ∀ c ∈ K₀, ρ (a c) f = f) (hx' : ∀ c ∈ K₀, ρ (a c) f' = f') {t t' : ι → ℂ}
    (e : ∀ j, hk K₀ (ρ.comp a) (T j) f = t j • f)
    (e' : ∀ j, hk K₀ (ρ.comp a) (T j) f' = t' j • f') : t = t' := by
  let m : H × p.ker →* Γ := MonoidHom.noncommCoprod a p.ker.subtype fun g δ => comm g δ δ.2
  have hm : ∀ h l, m (h, l) = a h * l := fun _ _ => rfl
  have hs : Function.Surjective m := fun g =>
    ⟨(p g, ⟨(a (p g))⁻¹ * g, by simp [MonoidHom.mem_ker, pa]⟩), by simp [hm]⟩
  have hi : ∀ c : H, m (c, 1) = a c := fun c => by simp [hm]
  have hρ : (ρ.comp m).comp (MonoidHom.inl H p.ker) = ρ.comp a := by
    ext1 c
    simp [hi]
  have hI : Irr (ρ.comp m) P := by
    refine ⟨hP.1, fun g => hP.2.1 _, fun P' hle hst => hP.2.2 P' hle fun g x hx => ?_⟩
    obtain ⟨z, rfl⟩ := hs g
    exact hst z x hx
  refine uniq_prod hKo hKc hI hT hc hf hf' h0 h0' (fun c hc' => ?_) (fun c hc' => ?_) ?_ ?_
  · simpa [hi] using hx c hc'
  · simpa [hi] using hx' c hc'
  · rw [hρ]; exact e
  · rw [hρ]; exact e'
end HeckeEigenvalueUniqueness
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvalueUniqueness
open Hk LocalHeckeLift HS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AdConj E} {w : Pl E}
  {ι : Type} [Fintype ι] [DecidableEq ι] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ}

structure Sec (C : AdConj E) (ψ : Spl B N w) (a : GLw w N →* FiniteAdelicUnitaryGroup₄ B C) : Prop where
  gv : ∀ g, a g ∈ LocalUnitarySubgroup₂ B C w
  pa : ∀ g, splitPlaceProjection C ψ (a g) = g
  comm : ∀ g δ, splitPlaceProjection C ψ δ = 1 → Commute (a g) δ

theorem exists_sec (hw : conjPlace E w ≠ w) (ψ : Spl B N w) : ∃ a : GLw w N →* FiniteAdelicUnitaryGroup₄ B C, Sec C ψ a := by
  obtain ⟨i, -, hr, hpr, hval⟩ := exists_iota (B := B) C hw
  let m : GLw w N →* (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom
  refine ⟨i.comp m, fun g => hr ▸ ⟨_, rfl⟩, fun g => ?_, fun g δ hδ => ?_⟩
  · ext : 1
    change ψ (pr B w (i (m g)).1.1) = g.val
    have := congrArg Units.val (hpr (m g))
    rw [coe_unitaryComponent] at this
    rw [this]; simp [m]
  · have h1 : pr B w δ.1.1 = 1 := by
      have := congrArg Units.val hδ
      change ψ (pr B w δ.1.1) = 1 at this
      exact ψ.injective (by rw [this, map_one])
    have h2 : pr B (conjPlace E w) δ.1.1 = 1 := by
      have := (G_loc (w := w) C rfl δ).1
      rwa [h1, localDagger_one, one_mul] at this
    refine G_ext C fun u => ?_
    change pr B u ((i (m g)).1.1 * δ.1.1) = pr B u (δ.1.1 * (i (m g)).1.1)
    rw [map_mul, map_mul]
    by_cases hu : u = w
    · subst hu; rw [h1, mul_one, one_mul]
    by_cases hu' : u = conjPlace E w
    · subst hu'; rw [h2, mul_one, one_mul]
    · rw [hval, localComponent_splitPlaceAdelicElement_of_ne C hu hu', one_mul, mul_one]

theorem kos_open : IsOpen (KOs w N : Set (GLw w N)) := by
  rw [kos_eq]; exact SymplecticTransfer.integralGLSubgroup_open

theorem kos_compact : IsCompact (KOs w N : Set (GLw w N)) := by
  rw [kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem Sec.kw {ψ : Spl B N w} {a : GLw w N →* FiniteAdelicUnitaryGroup₄ B C} (S : Sec C ψ a) {c : GLw w N} (hc : c ∈ KOs w N) :
    a c ∈ Kw C ψ := ⟨S.gv c, by rw [S.pa]; exact (mem_kos c).1 hc⟩

theorem hk_heckeIndicator_eq_smul {ψ : Spl B N w} {a : GLw w N →* FiniteAdelicUnitaryGroup₄ B C} (S : Sec C ψ a) {f : FiniteAdelicUnitaryGroup₄ B C → ι → ℂ}
    (hfix : ∀ u ∈ Kw C ψ, act τ u f = f) {j : ℕ} {t : ℂ} (h : IsHeckeEigenvectorAt C τ ψ j f t) :
    hk (KOs w N) ((act τ).comp a) (HeckeIndicator₂ w N j) f = t • f := by
  obtain ⟨J, h1, h2, h3⟩ := h
  let q : FiniteAdelicUnitaryGroup₄ B C → GLw w N ⧸ KOs w N := fun b => QuotientGroup.mk (splitPlaceProjection C ψ b)
  have hA : ∀ δ ∉ J.image q, HeckeIndicator₂ w N j δ.out = 0 := fun δ hδ => by
    by_contra hne
    have hT : δ.out ∈ HeckeDoubleCoset₂ w N j := by
      by_contra hn
      exact hne (Set.indicator_of_notMem hn _)
    obtain ⟨b, ⟨hb, hb'⟩, -⟩ := h2 (a δ.out) (S.gv _) (by rw [S.pa]; exact hT)
    refine hδ (Finset.mem_image.2 ⟨b, hb, ?_⟩)
    show q b = δ
    conv_rhs => rw [← QuotientGroup.out_eq' δ]
    refine QuotientGroup.eq.2 ((mem_kos _).2 ?_)
    have := hb'.2
    rwa [map_mul, map_inv, S.pa] at this
  have hinj : Set.InjOn q J := fun b hb b' hb' e => by
    have e' : (splitPlaceProjection C ψ b)⁻¹ * splitPlaceProjection C ψ b' ∈ KOs w N := QuotientGroup.eq.1 e
    have hg := (h1 b' hb').1
    have hT := (h1 b' hb').2
    have u1 : b' ∈ J ∧ b'⁻¹ * b' ∈ Kw C ψ := ⟨hb', by
      rw [inv_mul_cancel]; exact ⟨one_mem _, by rw [map_one]; exact (mem_kos 1).1 (one_mem _)⟩⟩
    have u2 : b ∈ J ∧ b⁻¹ * b' ∈ Kw C ψ := ⟨hb, mul_mem (inv_mem (h1 b hb).1) hg, by
      rw [map_mul, map_inv]; exact (mem_kos _).1 e'⟩
    exact (h2 b' hg hT).unique u2 u1
  rw [hk_apply_eq_sum_of_support_subset _ (J.image q) hA f, Finset.sum_image hinj, ← h3]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (KOs w N) (splitPlaceProjection C ψ b)
  have ho : (q b).out = splitPlaceProjection C ψ b * c := hc
  have hT : (q b).out ∈ HeckeDoubleCoset₂ w N j := by rw [ho]; exact mul_mem_Tset_right c.2 (h1 b hb).2
  have hu : b⁻¹ * a (q b).out ∈ Kw C ψ := ⟨mul_mem (inv_mem (h1 b hb).1) (S.gv _), by
    rw [map_mul, map_inv, S.pa, ho, inv_mul_cancel_left]; exact (mem_kos _).1 c.2⟩
  have e1 : a (q b).out = b * (b⁻¹ * a (q b).out) := by group
  have e2 : HeckeIndicator₂ w N j (q b).out = 1 := Set.indicator_of_mem hT _
  rw [e2, one_smul, MonoidHom.comp_apply, e1, map_mul, Module.End.mul_apply, hfix _ hu]

theorem uniq_same (hw : conjPlace E w ≠ w) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)} (hI : HS.Irr (act τ) π)
    (ψ : Spl B N w) {H H' : ℂ[X]} (h : HasHeckePolynomialAt C τ π ψ H) (h' : HasHeckePolynomialAt C τ π ψ H') : H = H' := by
  obtain ⟨a, S⟩ := exists_sec (C := C) hw ψ
  obtain ⟨f, hf, f0, fx, t, ht, rfl⟩ := h
  obtain ⟨f', hf', f0', fx', t', ht', rfl⟩ := h'
  have e := uniq_split (ι := {j // j ≤ N}) (T := fun j => HeckeIndicator₂ w N j.1) (t := fun j => t j.1)
    (t' := fun j => t' j.1) S.pa S.comm kos_open kos_compact hI (fun j => heckeFunction_heckeIndicator j.1)
    (fun j D hD => conv_comm (heckeFunction_heckeIndicator j.1) hD) hf hf' f0 f0' (fun c hc => fx _ (S.kw hc))
    (fun c hc => fx' _ (S.kw hc)) (fun j => hk_heckeIndicator_eq_smul S fx (ht j.1 j.2))
    (fun j => hk_heckeIndicator_eq_smul S fx' (ht' j.1 j.2))
  refine Finset.sum_congr rfl fun j hj => ?_
  have := congrFun e ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)⟩
  simp only at this
  rw [this]

theorem hpoly_tr (hw : conjPlace E w ≠ w) {ψ ψ' : Spl B N w} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}
    (hst : ∀ g, ∀ f ∈ π, act τ g f ∈ π) {H : ℂ[X]} (hH : HasHeckePolynomialAt C τ π ψ' H) : HasHeckePolynomialAt C τ π ψ H := by
  obtain ⟨a, S⟩ := exists_sec (C := C) hw ψ
  obtain ⟨y, hy⟩ := inner (ψ.symm.trans ψ')
  have hh : a y ∈ LocalUnitarySubgroup₂ B C w := S.gv y
  have hc : ∀ u, splitPlaceProjection C ψ' u = splitPlaceProjection C ψ (a y * u * (a y)⁻¹) := fun u => by
    rw [map_mul, map_mul, map_inv, S.pa]
    ext1
    have := hy (ψ (pr B w u.1.1))
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at this
    change ψ' (pr B w u.1.1) = y.val * ψ (pr B w u.1.1) * (y⁻¹).val
    rw [← this, mul_assoc, Units.mul_inv, mul_one]
  have hG : ∀ x, a y * x * (a y)⁻¹ ∈ LocalUnitarySubgroup₂ B C w ↔ x ∈ LocalUnitarySubgroup₂ B C w := fun x => by
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem hh), Subgroup.mul_mem_cancel_left _ hh]
  have hK : ∀ x, x ∈ Kw C ψ' ↔ a y * x * (a y)⁻¹ ∈ Kw C ψ := fun x => by
    change (x ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ' x ∈ IntegralGLSet w N) ↔ (_ ∈ LocalUnitarySubgroup₂ B C w ∧ splitPlaceProjection C ψ _ ∈ IntegralGLSet w N)
    rw [hG, hc x]
  obtain ⟨f, hf, f0, fx, t, ht, rfl⟩ := hH
  refine ⟨act τ (a y) f, hst _ _ hf, fun e => f0 ?_, fun u hu => ?_, t, fun j hj => ?_, rfl⟩
  · have := congrArg (act τ (a y)⁻¹) e
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
    exact this
  · have h1 : (a y)⁻¹ * u * a y ∈ Kw C ψ' := (hK _).2 (by
      have : a y * ((a y)⁻¹ * u * a y) * (a y)⁻¹ = u := by group
      rwa [this])
    have e : u * a y = a y * ((a y)⁻¹ * u * a y) := by group
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, fx _ h1]
  · obtain ⟨J, h1, h2, h3⟩ := ht j hj
    let c : FiniteAdelicUnitaryGroup₄ B C → FiniteAdelicUnitaryGroup₄ B C := fun x => a y * x * (a y)⁻¹
    have hci : Function.Injective c := fun x x' e => by
      simpa [c] using e
    have hcm : ∀ x x', c x⁻¹ * c x' = c (x⁻¹ * x') := fun x x' => by
      simp only [c]; group
    refine ⟨J.image c, fun b hb => ?_, fun g hg hT => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨(hG x).2 (h1 x hx).1, by rw [← hc x]; exact (h1 x hx).2⟩
    · have ec : c ((a y)⁻¹ * g * a y) = g := by simp only [c]; group
      have hg' : (a y)⁻¹ * g * a y ∈ LocalUnitarySubgroup₂ B C w := (hG _).1 (by rw [show a y * _ * _ = g from ec]; exact hg)
      have hT' : splitPlaceProjection C ψ' ((a y)⁻¹ * g * a y) ∈ HeckeDoubleCoset₂ w N j := by
        rw [hc]; rw [show a y * _ * _ = g from ec]; exact hT
      obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := h2 _ hg' hT'
      refine ⟨c x, ⟨Finset.mem_image_of_mem c hx, ?_⟩, ?_⟩
      · have := (hK _).1 hx'
        rw [show (c x)⁻¹ = c x⁻¹ by simp only [c]; group]
        have e2 : a y * (x⁻¹ * ((a y)⁻¹ * g * a y)) * (a y)⁻¹ = c x⁻¹ * g := by
          conv_rhs => rw [← ec, hcm]
        rwa [e2] at this
      · rintro b ⟨hb, hb'⟩
        obtain ⟨x', hx'', rfl⟩ := Finset.mem_image.1 hb
        refine congrArg c (hu x' ⟨hx'', (hK _).2 ?_⟩)
        have e2 : a y * (x'⁻¹ * ((a y)⁻¹ * g * a y)) * (a y)⁻¹ = (c x')⁻¹ * g := by
          simp only [c]; group
        rwa [e2]
    · rw [Finset.sum_image fun _ _ _ _ e => hci e, ← map_smul, ← h3, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have e : c x * a y = a y * x := by simp only [c]; group
      rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]

theorem uniq_act (hw : conjPlace E w ≠ w) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)} (hI : HS.Irr (act τ) π)
    (ψ ψ' : Spl B N w) {H H' : ℂ[X]} (h : HasHeckePolynomialAt C τ π ψ H) (h' : HasHeckePolynomialAt C τ π ψ' H') : H = H' :=
  uniq_same hw hI ψ h (hpoly_tr hw hI.2.1 h')
end HeckeEigenvalueUniqueness
namespace Cg
theorem uniqH_holds : HeckePolynomialUniqueness := by
  intro k _ _ B _ _ _ _ _ N C S A a π _ _ _ _ hc w ψ ψ' H H' hw h h'
  exact HeckeEigenvalueUniqueness.uniq_act hw ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩ ψ ψ' h h'
end Cg
end UnitarySimilitudeShimura
end
end
