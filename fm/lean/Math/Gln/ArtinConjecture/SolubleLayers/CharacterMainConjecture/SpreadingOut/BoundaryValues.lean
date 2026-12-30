import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Statement
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
noncomputable section
namespace ArtinSoluble.C.Spread
open P PadicHodge Filter

variable {p : ℕ} [hp : Fact p.Prime] {𝕂 σ N : Type} [NormedField 𝕂] [NormedAlgebra (Qp p) 𝕂] [Fintype σ] {f r n : ℕ}
  {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} {J : Set (ZMod f)} {τ : ZMod f} {π : Γ p → σ → ℤ_[p]} {ℓ : σ → ℚ_[p]} {a : ℚ_[p]}

variable (H μ J) in
def bk : Bool → Set (Γ p → Qp p)
  | true => {c ∈ P.Z1 H (P.ofChar μ) | ∀ τ ∈ J, KerExpStar H (P.ofChar μ) (P.idem p f τ) c}
  | false => P.B1 H (P.ofChar μ) ∩ P.Z1 H (P.ofChar μ) ∪ {c ∈ P.Z1 H (P.ofChar μ) | ∃ τ ∉ J, ImExp H (P.ofChar μ) (P.idem p f τ) c}

variable (μ J) in
def Allows : Bool → Prop
  | true => ∀ τ ∈ J, ∀ s, P.Over f s τ → ∃ j : ℕ, P.wt μ s = -j
  | false => ∀ τ ∉ J, ∀ s, P.Over f s τ → ∃ j : ℕ, P.wt μ s = j + 1

variable (𝕂) in
def forms (V : Set (Γ p → Qp p)) (c : N → Γ p → Qp p) : Submodule 𝕂 (N → 𝕂) :=
  .span 𝕂 {x | ∃ L : Module.Dual (Qp p) _, (∀ v ∈ V, L v = 0) ∧ x = fun j => algebraMap _ 𝕂 (L (c j))}

theorem isChar_along (h : P.IsChar H μ) (hπ : P.IsHom H π) (χ) : P.IsChar H (μ * along π χ) :=
  ⟨fun a ha b hb => by simp only [Pi.mul_apply, along, h.1 a ha b hb, hπ.1 a ha b hb, ofAdd_add, map_mul, mul_mul_mul_comm],
    h.2.mul ((Units.continuous_val.comp χ.continuous).comp_continuousOn hπ.2)⟩

theorem isChar_dagger (h : P.IsChar H μ) : P.IsChar H (epsL / μ) :=
  ⟨fun a ha b hb => by simp only [Pi.div_apply, h.1 a ha b hb, PadicPeriodWeights.isChar_eps.1 a ha b hb, mul_div_mul_comm],
    (PadicPeriodWeights.isChar_eps.2.div h.2 fun _ _ => Units.ne_zero _).congr fun _ _ => by simp⟩

theorem along_mul (θ χ : Chars p σ) : μ * along π (θ * χ) = μ * along π χ * along π θ := by
  rw [mul_comm θ, mul_assoc]; rfl

theorem wt_finite (hH : IsOpen (H : Set (Γ p))) (h : P.IsChar H μ) (hπ : P.IsHom H π) {θ} (hθ : IsOfFinOrder θ) :
    P.wt (μ * along π θ) = P.wt μ := funext fun s => by
  rw [wt_mul hH h (by simpa using isChar_along (μ := 1) ⟨by simp, continuousOn_const⟩ hπ θ), add_eq_left]
  exact wt_of_finOrder hH fun g _ => (MonoidHom.mk' (along π · g) fun _ _ => rfl).isOfFinOrder hθ

theorem eventually_not_period (z : Roots p) (h2 : p ≠ 2) (hH : IsOpen (H : Set (Γ p))) (h : P.IsChar H μ) (hπ : P.IsHom H π)
    (a0 : a ≠ 0) (hℓ : ∀ g ∈ H, ∑ i, ℓ i * π g i = a * logEps g) :
    ∀ᶠ n in atTop, ¬ HasBePeriod H (P.ofChar (μ * along π (z.θ ℓ n))) := by
  obtain ⟨g, hg, g0⟩ : ∃ g ∈ H, logEps g ≠ 0 := by
    by_contra! e
    exact one_ne_zero ((HasWt.eps (s := (1 : Γ p))).unique (HasWt.zero.congr
      (eventually_of_mem (hH.mem_nhds H.one_mem) fun g hg => by rw [← PadicPeriodWeights.logEps_eq, e g hg, map_zero])))
  by_contra fr
  obtain ⟨m, hm⟩ := Frequently.exists fr
  have big : Tendsto (fun n : ℕ => ‖a * logEps g / (p : ℚ_[p]) ^ n‖) atTop atTop := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt)).const_mul_atTop (norm_pos_iff.2 (mul_ne_zero a0 g0))
  refine fr ((big.eventually_gt_atTop (1 + ‖a * logEps g / (p : ℚ_[p]) ^ m‖)).mono fun n lt hn => lt.not_ge ?_)
  have := mul_left_cancel (eqOn_of_bePeriod h2 hH (isChar_along h hπ _) (isChar_along h hπ _)
    (by simp only [wt_finite hH h hπ (z.isOfFinOrder_θ ..)]) hn hm hg)
  refine sub_le_iff_le_add.1 ((norm_sub_norm_le ..).trans ((z.ker _).1 ?_))
  rw [ofAdd_sub, map_div, div_eq_one, ← hℓ g hg]; exact this

theorem exists_comb {v : Fin r → Fin r → Qp p} (h : ∀ a : Fin r → Qp p, ∑ i, a i • v i = 0 → a = 0) (x) :
    ∃ a : Fin r → Qp p, ∑ i, a i • v i = x :=
  LinearMap.surjective_of_injective ((injective_iff_map_eq_zero (Fintype.linearCombination (Qp p) v)).2 h) x

theorem mem_span_blochKato_of_vanishing [NeZero f] (h2 : p ≠ 2) (hf : IsExt f H) (hr : f * r = H.index) (h : P.IsChar H μ)
    {κ : (Γ p → Qp p) →ₗ[Qp p] ZMod f → Fin r → Qp p} (G : IsGraded H (P.ofChar μ) n κ) (hn : (n : ZMod f) = 0)
    (e1 : ¬ HasBePeriod H (P.ofChar μ)) (e2 : ¬ HasBePeriod H (P.ofChar (epsL / μ))) {k} (hw : Allows μ J k) :
    (∀ c ∈ bk H μ J k, ∀ τ ∈ J, κ c τ = 0) ∧
      ∀ c ∈ P.Z1 H (P.ofChar μ), (∀ τ ∈ J, κ c τ = 0) → c ∈ Submodule.span (Qp p) (bk H μ J k) := by
  obtain ⟨z⟩ := Roots.nonempty (p := p)
  obtain ⟨r', e, embs⟩ := hf.exists_embeddings_over
  obtain rfl := mul_left_cancel₀ (NeZero.ne f) (hr.trans e.symm)
  obtain ⟨-, ker, ex, st⟩ := G
  simp only [hn, add_zero] at ex st
  cases k
  · refine ⟨fun c hc τ hτ => hc.elim (fun b => congrFun ((ker c b.2).2 b.1) τ)
      fun ⟨a, ν, hν, b⟩ => ex c a ν b τ (ne_of_mem_of_not_mem hτ hν), fun c hc c0 => ?_⟩
    have (τ : ZMod f) : ∃ y ∈ P.Z1 H (P.ofChar μ) ⊓ .span _ (bk H μ J false), κ y = Pi.single τ (κ c τ) := by
      by_cases hτ : τ ∈ J
      · exact ⟨0, zero_mem _, by simp [c0 τ hτ]⟩
      obtain ⟨s, s1, s2, -⟩ := embs τ
      choose y Ω hy using fun i => (hw τ hτ _ (s1 i)).elim fun _ => exists_isExpAt z h2 hf.1 h
      have yZ (i) := (hy i).mem z h2 hf.1 h
      have im (i) := (imExp_iff z h2 hf.1 h (NeZero.pos f) hf (hw τ hτ)).2 (Submodule.subset_span ⟨_, _, s1 i, hy i⟩)
      have m (a : Fin r → Qp p) : ∑ i, a i • y i ∈ P.Z1 H (P.ofChar μ) ⊓ .span _ (bk H μ J false) :=
        sum_mem fun i _ => Submodule.smul_mem _ _ ⟨yZ i, Submodule.subset_span (.inr ⟨yZ i, τ, hτ, im i⟩)⟩
      have v (a : Fin r → Qp p) : κ (∑ i, a i • y i) = Pi.single τ (∑ i, a i • κ (y i) τ) := funext fun ν => by
        by_cases e : ν = τ
        · simp [e]
        · simp [e, fun i => ex _ (yZ i) τ (im i) ν e]
      obtain ⟨a, ha⟩ := exists_comb (v := fun i => κ (y i) τ) (fun a e => exp_independent z h2 hf.1 h s2 (e1 ·.1) hy
        ((ker _ (m a).1).1 (by rw [v, e, Pi.single_zero]))) (κ c τ)
      exact ⟨_, m a, by rw [v, ha]⟩
    choose y hy e using this
    have m : c - ∑ τ, y τ ∈ P.Z1 H (P.ofChar μ) := sub_mem hc (sum_mem fun τ _ => (hy τ).1)
    exact (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ fun τ _ => (hy τ).2)).1
      (Submodule.subset_span (.inl ⟨(ker _ m).1 (by simp [e, Finset.univ_sum_single]), m⟩))
  refine ⟨fun c hc τ hτ => ?_, fun c hc c0 => Submodule.subset_span ⟨hc, fun τ hτ => st c hc τ (c0 τ hτ)⟩⟩
  obtain ⟨s, s1, s2, -⟩ := embs τ
  choose y yZ hy using expStar_independent z h2 hf.1 h s2 (e2 ·.1) fun i => hw τ hτ _ (s1 i)
  have key (c) (hc : c ∈ P.Z1 H (P.ofChar μ)) (k : KerExpStar H (P.ofChar μ) (P.idem p f τ) c) (a : Fin r → Qp p)
      (e : ∑ i, a i • κ (y i) τ = κ c τ) : a = 0 := funext fun i => by
    obtain ⟨L, Ω, Ω0, -, hL⟩ := expStar_linear z h2 hf.1 h (hw τ hτ _ (s1 i)).choose_spec
    have L0 {c} (hc : c ∈ P.Z1 H (P.ofChar μ)) : L c = 0 ↔ expStar z μ (s i) c = 0 := by
      rw [hL c hc, div_eq_zero_iff, or_iff_left Ω0]; exact (map_eq_zero (algebraMap (Qp p) ℂ_[p])).symm
    have L1 {c} (hc : c ∈ P.Z1 H (P.ofChar μ)) (k : KerExpStar H (P.ofChar μ) (P.idem p f τ) c) : L c = 0 := (L0 hc).2 ((kerExpStar_iff z h2 hf.1 h (NeZero.pos f) hf (hw τ hτ) hc).1 k _ (s1 i))
    have m : ∑ i, a i • y i - c ∈ P.Z1 H (P.ofChar μ) := sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (yZ i)) hc
    have := L1 m (st _ m τ (by simp [e]))
    rw [map_sub, L1 hc k, map_sum, Fintype.sum_eq_single i fun j hj => by simp [L0 (yZ j), hy, hj.symm]] at this
    simpa [L0 (yZ i), hy] using this
  obtain ⟨a, ha⟩ := exists_comb (v := fun i => κ (y i) τ)
    (fun a e => key 0 (zero_mem _) (st 0 (zero_mem _) τ (by simp)) a (by simpa using e)) (κ c τ)
  simp [← ha, key c hc.1 (hc.2 τ hτ) a ha]

theorem exists_boundaryValue_universal_pow (P101 : PadicPeriodTheoremForCharacter p) (h7 : 7 ≤ p) (f2 : 0 < f) (B : Boundary p 𝕂) (hf : IsExt f H) (hr : f * r = H.index)
    (h : P.IsChar H μ) (hπ : P.IsHom H π) (ha : ‖a‖ = 1) (hℓ : ∀ g ∈ H, ∑ i, ℓ i * π g i = a * logEps g) {𝓕 : Filter ℕ}
    (h𝓕 : 𝓕 ≤ ofType f 0 0) (J : Finset (ZMod f)) :
    ∃ 𝔟 : J × Fin r → (Chars p σ → Γ p → Qp p) → MvPowerSeries σ B.F, ∀ (N : Type) (c : N → _),
      (∀ j, IsFamily H π (P.ofChar μ) (c j)) → ∀ k χ, Allows (μ * along π χ) (J : Set (ZMod f)) k →
        HasBoundaryValue B ℓ 𝓕 (fun ξ => forms 𝕂 (bk H (μ * along π ξ) (J : Set (ZMod f)) k) (c · ξ)) (fun i j => 𝔟 i (c j)) χ := by
  have a0 : a ≠ 0 := by rintro rfl; simp at ha
  have h2 : p ≠ 2 := by omega
  have : NeZero f := ⟨by omega⟩
  let z : Roots p := ⟨B.e.comp ⟨(AddMonoidHom.mulLeft a).toMultiplicative, continuous_const_mul a⟩,
    fun x => (B.ker (a * x)).trans (by simp [ha])⟩
  have θ (n) : z.θ (a⁻¹ • ℓ) n = B.θ ℓ n := ContinuousMonoidHom.ext fun g => congrArg (fun x => B.e (.ofAdd x))
    (show a * ((∑ i, a⁻¹ * ℓ i * g.toAdd i) / (p : ℚ_[p]) ^ n) = (∑ i, ℓ i * g.toAdd i) / (p : ℚ_[p]) ^ n by
      simp [mul_assoc, ← Finset.mul_sum, mul_div_assoc', a0])
  have tw (ν) : P.twist (P.ofChar μ) ν = P.ofChar (μ * ν) := funext fun g => by simp [P.twist, P.ofChar, smul_smul, mul_comm]
  obtain ⟨b : _ → _ → _ → MvPowerSeries σ B.F, bd, hb⟩ := P101 h7 f f2 𝕂 { B with toRoots := z } H σ π (a⁻¹ • ℓ) μ r hf hπ
    (fun g hg => by simp [mul_assoc, ← Finset.mul_sum, hℓ g hg, a0]) h hr
  refine ⟨fun i c => b c i.1 i.2, fun N c hc k χ hw => ?_⟩
  obtain ⟨g : _ → GL _ B.F, κ, G, T⟩ := hb χ
  simp only [θ, tw] at G T
  have le (g : ZMod f → Matrix (Fin r) (Fin r) B.F) (x : N → ZMod f → Fin r → B.F) :
      (rows fun (i : J × Fin r) j => (g i.1).mulVec (x j i.1) i.2) ≤ rows fun (i : J × Fin r) j => x j i.1 i.2 :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun l => if l.1 = i.1 then g i.1 i.2 l.2 else 0, by
        ext; simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, ite_apply]⟩)
  refine ⟨fun _ _ => bd .., fun i j => ⟨((g i.1).1.mulVec (fun l => ev (b (c j) i.1 l) χ) i.2, _), T _ (hc j) i.1 i.2⟩,
    le_antisymm ?_ (le (g ·) fun j ν l => ev (b (c j) ν l) χ), ?_⟩
  · simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using
      le (fun ν => (g ν)⁻¹.1) fun j ν => (g ν).1.mulVec fun l => ev (b (c j) ν l) χ
  have hχ := isChar_along h hπ χ
  refine h𝓕 (eventually_inf_principal.2 ?_)
  filter_upwards [G, eventually_not_period B.toRoots h2 hf.1 hχ hπ a0 hℓ,
    eventually_not_period (π := -π) (ℓ := ℓ) B.toRoots h2 hf.1 (isChar_dagger hχ)
      ⟨fun x hx y hy => by simp [hπ.1 x hx y hy, add_comm], hπ.2.neg⟩ (neg_ne_zero.2 a0) (by simpa using hℓ)] with n G e1 e2 hn
  obtain ⟨m1, m2⟩ := mem_span_blochKato_of_vanishing (J := J) (k := k) h2 hf hr (isChar_along h hπ _) G (by simpa using hn) (by rwa [along_mul])
    (by rwa [along_mul, ← div_div, div_eq_mul_inv _ (along _ _), show (along π (B.θ ℓ n))⁻¹ = along (-π) (B.θ ℓ n) from
      funext fun g => by simp [along]])
    (by cases k <;> rwa [Allows, along_mul, wt_finite hf.1 hχ hπ (B.isOfFinOrder_θ ..)])
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun i =>
    ⟨.proj i.2 ∘ₗ .proj i.1.1 ∘ₗ κ n, fun v hv => congrFun (m1 v hv _ i.1.2) _, rfl⟩))
  rintro _ ⟨L, hL, rfl⟩
  let Y := P.Z1 H (P.ofChar (μ * along π (B.θ ℓ n * χ)))
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker (K := L.domRestrict Y)
    (L := fun i : J × Fin r => LinearMap.proj (φ := fun _ => Qp p) i.2 ∘ₗ .proj i.1.1 ∘ₗ (κ n).domRestrict Y) fun y hy =>
      by exact (Submodule.span_le (p := LinearMap.ker L)).2 hL (m2 y y.2 fun τ hτ => funext fun i => (Submodule.mem_iInf _).1 hy (⟨τ, hτ⟩, i)))
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => algebraMap _ _ (t i), funext fun j => ?_⟩
  have m : c j (B.θ ℓ n * χ) ∈ Y := by simpa only [tw] using (hc j).1 (B.θ ℓ n * χ)
  simpa [Algebra.smul_def] using congr(algebraMap _ 𝕂 ($ht ⟨_, m⟩))

end ArtinSoluble.C.Spread
