import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Nullstellensatz
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace V] [TopologicalSpace V'] {D : Disc p ι X} {P f : ι → X → ℂ_[p]} {v : V → X}
  {Ψ Ψ' : V → ℂ_[p]} {e e' g u u' w w' : X → ℂ_[p]} {α : M p ι}

namespace ReciprocityFractions
section
variable {σ τ : Type} {F : σ → X → ℂ_[p]} {G : τ → X → ℂ_[p]} {N : Submodule D.hol (X → ℂ_[p])}
theorem gen (i : σ) : F i ∈ D.ideal F := Submodule.subset_span ⟨i, rfl⟩
theorem lmul (hg : g ∈ D.hol) (h : u ∈ N) : g * u ∈ N := N.smul_mem ⟨g, hg⟩ h
theorem ofEq (h : u ∈ N) (e : w = u) : w ∈ N := e ▸ h
theorem cmem (c : ℂ_[p]) : (fun _ => c) ∈ D.hol := const_mem trivial
theorem smul_mem_hol (c : ℂ_[p]) (h : g ∈ D.hol) : c • g ∈ D.hol := mul_mem (cmem c) h

@[elab_as_elim] theorem ind {Q : (X → ℂ_[p]) → Prop} (h : u ∈ D.ideal F) (h1 : ∀ i, Q (F i)) (h0 : Q 0)
    (ha : ∀ a b, Q a → Q b → Q (a + b)) (hm : ∀ a ∈ D.hol, ∀ b, Q b → Q (a * b)) : Q u :=
  Submodule.span_induction (p := fun x _ => Q x) (by rintro _ ⟨i, rfl⟩; exact h1 i) h0 (fun a b _ _ => ha a b)
    (fun a b _ => hm a.1 a.2 b) h

theorem toHol (h : u ∈ D.ideal F) (hF : ∀ i, F i ∈ D.hol) : u ∈ D.hol :=
  ind h hF (zero_mem _) (fun _ _ => add_mem) fun _ a _ => mul_mem a
theorem vanish (h : u ∈ D.ideal F) {x : X} (hF : ∀ i, F i x = 0) : u x = 0 :=
  ind h hF rfl (fun _ _ a b => by simp [a, b]) fun _ _ _ b => by simp [b]
theorem kills (h : u ∈ D.ideal F) (hF : ∀ i, e * F i ∈ N) : e * u ∈ N :=
  ind h hF (by simp) (fun _ _ a b => ofEq (add_mem a b) (by ring)) fun _ a _ b => ofEq (lmul a b) (by ring)
theorem incl (h : u ∈ D.ideal F) (hF : ∀ i, F i ∈ N) : u ∈ N :=
  ind h hF (zero_mem _) (fun _ _ => add_mem) fun _ a _ => lmul a
theorem back {E : Disc p κ Y} {φ : Y → X} {N : Submodule E.hol (Y → ℂ_[p])} (hφ : E.IsMor D ⊤ φ) (h : u ∈ D.ideal F)
    (hF : ∀ i, F i ∘ φ ∈ N) : u ∘ φ ∈ N :=
  ind h hF N.zero_mem (fun _ _ => N.add_mem) fun _ a _ b => lmul (hφ.comp_mem a) b
theorem vanish₂ (h : u ∈ D.ideal F ⊔ D.ideal G) {x : X} (hF : ∀ i, F i x = 0) (hG : ∀ i, G i x = 0) : u x = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  simp [vanish ha hF, vanish hb hG]

def holomorphicIdeal (N : Submodule D.hol (X → ℂ_[p])) : Ideal D.hol where
  carrier := {g | g.1 ∈ N}
  zero_mem' := N.zero_mem
  add_mem' := N.add_mem
  smul_mem' c _ := N.smul_mem c
theorem mem_holomorphicIdeal {g : D.hol} : g ∈ holomorphicIdeal N ↔ g.1 ∈ N := Iff.rfl
end

theorem vec_mem {A : Matrix ι ι (X → ℂ_[p])} (hA : ∀ i j, A i j ∈ D.hol) (i : ι) : A.mulVec f i ∈ D.ideal f :=
  sum_mem fun j _ => lmul (hA i j) (gen j)

theorem det_hol {A : Matrix ι ι (X → ℂ_[p])} (hA : ∀ i j, A i j ∈ D.hol) : A.det ∈ D.hol := by
  rw [Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hA _ _)

theorem p_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem unit_int (r : D.int) : IsUnit (1 + p * r) := by
  have := IsAdicComplete.le_jacobson_bot (D.defIdeal (padicComplexIntegers₄ p)) (Ideal.subset_span (Set.mem_insert _ _))
  rw [add_comm]; exact Ideal.mem_jacobson_bot.1 this r

theorem inv_int (hr : u ∈ D.int) : ∃ t ∈ D.hol, t * (1 - (p : ℂ_[p]) • u) = 1 := by
  obtain ⟨t, ht⟩ := (unit_int (-⟨u, hr⟩ : D.int)).exists_left_inv
  refine ⟨t, mem_hol t.2, ?_⟩
  simpa [Algebra.smul_def, sub_eq_add_neg] using congrArg Subtype.val ht

theorem le_rad (x : X) (i : ι) : ‖D.T x i 1‖ ≤ D.rad x := norm_le_pi_norm (fun i => D.T x i 1) i

theorem rad_le {x : X} {ρ : ℝ} : D.rad x ≤ ρ ↔ 0 ≤ ρ ∧ ∀ i, ‖D.T x i 1‖ ≤ ρ :=
  ⟨fun h => ⟨(norm_nonneg _).trans h, fun i => (le_rad x i).trans h⟩, fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2⟩

theorem rad_prod_le {E : Disc p κ Y} {x : X × Y} {ρ : ℝ} : (D.prod E).rad x ≤ ρ ↔ D.rad x.1 ≤ ρ ∧ E.rad x.2 ≤ ρ := by
  simp only [rad_le, Sum.forall]
  exact and_and_left

theorem cont (hv : D.IsZeros f v) (hg : g ∈ D.hol) : Continuous fun a => g (v a) :=
  continuous_iff_continuousAt.2 fun a => tendsto_of_T hg fun i b => (hv.cont i b).tendsto a

theorem compact (hv : D.IsZeros f v) (hP : D.IsSys P) : IsCompact {a | ∀ i, P i (v a) = 0} := by
  obtain ⟨hi, ε, hε, b, A, -, -, hA⟩ := hP
  have : ∀ᶠ ρ : ℝ in 𝓝 1, 0 < ρ ∧ ∀ i, ε < ρ ^ ((b.e i : ℚ) : ℝ) :=
    (lt_mem_nhds one_pos).and (eventually_all.2 fun i =>
      (Real.continuousAt_rpow_const 1 _ (.inl one_ne_zero)).eventually (lt_mem_nhds (by simpa)))
  obtain ⟨ρ, h1, h0, h⟩ := this.exists_lt
  refine (hv.proper ρ h1).of_isClosed_subset ?_ fun a ha => rad_le.2 ⟨h0.le, fun i => not_lt.1 fun hlt => ?_⟩
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (cont hv (mem_hol (hi i))) continuous_const
  · have := hA i (v a)
    rw [show A.mulVec P i (v a) = 0 by simp [Matrix.mulVec, dotProduct, ha _], sub_zero, pows, norm_addChar] at this
    exact (h i).not_ge ((Real.rpow_le_rpow h0.le hlt.le (by exact_mod_cast PInvertedNaturals.nonneg _)).trans this)

theorem pow_near {σ : Type} [Fintype σ] {Q : σ → X → ℂ_[p]} (hv : D.IsZeros f v) (hQ : ∀ i, Q i ∈ D.hol) (hg : g ∈ D.hol)
    {ρ ρ' ε : ℝ} (hρ : ρ < ρ') (h1 : ρ' < 1) (hε : 0 < ε)
    (h : ∀ a, D.rad (v a) ≤ ρ' → (∀ i, Q i (v a) = 0) → ‖g (v a)‖ < 1) :
    ∃ n : ℕ, ∃ u ∈ D.ideal f ⊔ D.ideal Q, u ∈ D.hol ∧ ∀ x, D.rad x ≤ ρ → ‖g x ^ n - u x‖ ≤ ε := by
  have hF : ∀ i, Sum.elim f Q i ∈ D.hol := Sum.rec hv.mem hQ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ x, D.rad x ≤ ρ' → (∀ i, ‖Sum.elim f Q i x‖ ≤ 1 / (k + 1)) → ‖g x‖ ≤ 1 - 1 / (k + 1) := by
    by_contra! H
    choose x hr hs hb using H
    have t : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) (hyperfilter ℕ) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    have z i := squeeze_zero_norm (hs · i) t
    obtain ⟨a, ha⟩ := hv.near ρ' h1 ((hyperfilter ℕ).map x) (eventually_map.2 (.of_forall hr)) fun i => z (.inl i)
    have lim {g} (hg : g ∈ D.hol) := tendsto_of_T (l := (hyperfilter ℕ : Filter ℕ)) (x := x) (y := v a) hg ha
    refine (h a ?_ fun i => tendsto_nhds_unique (lim (hQ i)) (z (.inr i))).not_ge ?_
    · exact le_of_tendsto' (tendsto_pi_nhds.2 fun i => lim (T_mem i 1)).norm hr
    · simpa using le_of_tendsto_of_tendsto' (t.const_sub 1) (lim hg).norm fun k => (hb k).le
  obtain ⟨n, u, hu, h⟩ := exists_pow_near hF hg hρ h1 (by positivity) (sub_lt_self _ (by positivity)) hε hk
  refine ⟨n, u, ?_, toHol hu hF, h⟩
  rwa [ideal, Set.Sum.elim_range, Submodule.span_union] at hu

theorem pow_mem_pos (hv : D.IsZeros f v) (hP : D.IsSys P) (hg : g ∈ D.hol)
    (h : ∀ a, (∀ i, P i (v a) = 0) → ‖g (v a)‖ < 1) :
    ∃ n : ℕ, ∃ r ∈ D.int, g ^ (n + 1) - (p : ℂ_[p]) • r ∈ D.ideal f ⊔ D.ideal P := by
  obtain ⟨ρ, hρ, ε, hε, H⟩ := hP.exists_rem_int
  obtain ⟨ρ', h1, h2⟩ := exists_between hρ
  have p0 := norm_pos_iff.2 (p_ne (p := p))
  obtain ⟨n, u, hu, uh, hn⟩ := pow_near hv (fun i => mem_hol (hP.1 i)) hg h1 h2 (mul_pos p0 hε) fun a _ => h a
  obtain ⟨r, hr, h⟩ := H ((p : ℂ_[p])⁻¹ • (g ^ n - u)) (smul_mem_hol _ (sub_mem (pow_mem hg n) uh)) fun x hx => by
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ p0]; exact hn x hx
  have : g ^ n - (p : ℂ_[p]) • r ∈ D.ideal f ⊔ D.ideal P :=
    ofEq (add_mem hu (Submodule.mem_sup_right (lmul (cmem (p : ℂ_[p])) h))) (by
      have := p_ne (p := p)
      ext x; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring)
  cases n with
  | succ n => exact ⟨n, r, hr, this⟩
  | zero =>
    obtain ⟨t, ht, e⟩ := inv_int hr
    exact ⟨0, 0, zero_mem _, ofEq (lmul hg (lmul ht this)) (by rw [pow_zero, e]; simp)⟩

theorem inv_small (hv : D.IsZeros f v) (hP : D.IsSys P) (hg : g ∈ D.hol)
    (h : ∀ a, (∀ i, P i (v a) = 0) → ‖g (v a)‖ < 1) : ∃ t ∈ D.hol, 1 - t * (1 - g) ∈ D.ideal f ⊔ D.ideal P := by
  obtain ⟨n, r, hr, h⟩ := pow_mem_pos hv hP hg h
  obtain ⟨t, ht, e⟩ := inv_int hr
  refine ⟨t * ∑ i ∈ .range (n + 1), g ^ i, mul_mem ht (sum_mem fun i _ => pow_mem hg i), ofEq (lmul ht h) ?_⟩
  rw [mul_assoc, geom_sum_mul_neg]
  generalize (p : ℂ_[p]) • r = s at e
  linear_combination -e

variable (D f) in
def Supp (e : X → ℂ_[p]) : Prop := ∃ P, D.IsSys P ∧ ∀ i, e * P i ∈ D.ideal f

theorem supp_zero : Supp D f 0 := ⟨_, isSys_pows ⟨1, fun _ => one_pos⟩, by simp⟩
theorem Supp.mul (h : Supp D f e) (hg : g ∈ D.hol) : Supp D f (e * g) :=
  h.imp fun _ h => ⟨h.1, fun i => ofEq (lmul hg (h.2 i)) (by ring)⟩
theorem Supp.add (h : Supp D f e) (h' : Supp D f e') : Supp D f (e + e') := by
  obtain ⟨⟨P, hP, h⟩, ⟨Q, hQ, h'⟩⟩ := And.intro h h'
  obtain ⟨A, B, hA, hB, q, s⟩ := hP.exists_le hQ
  refine ⟨_, s, fun i => ofEq (add_mem (kills (vec_mem (fun i j => mem_hol (hA i j)) i) h)
    (kills (vec_mem (fun i j => mem_hol (hB i j)) i) h')) (by rw [q]; ring)⟩
end ReciprocityFractions

namespace IsZeros
theorem exists_eq (h : D.IsZeros f v) {x : X} (hx : ∀ i, f i x = 0) : ∃ a, v a = x := by
  obtain ⟨a, ha⟩ := h.near _ (D.rad_lt x) (pure x) (by simp) fun i => hx i ▸ tendsto_pure_nhds (f i) x
  exact ⟨a, D.inj (funext fun i => AddChar.ext _ _ fun b => tendsto_nhds_unique (ha i b) (tendsto_pure_nhds _ x))⟩

theorem pow (h : D.IsZeros f v) {k : ι → ℕ} (hk : ∀ i, k i ≠ 0) : D.IsZeros (fun i => f i ^ k i) v := by
  refine ⟨fun i => pow_mem (h.mem i) _, fun i a => by simp [h.zero, hk], h.inj, h.cont, h.proper,
    fun ρ hρ U hU t => h.near ρ hρ U hU fun i => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 (t i) _ (pow_pos hε (k i))] with x hx
  exact lt_of_pow_lt_pow_left₀ (k i) hε.le (by simpa using hx)

theorem comp (h : D.IsZeros f v) (s : V' ≃ₜ V) : D.IsZeros f (v ∘ s) :=
  ⟨h.mem, fun i _ => h.zero i _, h.inj.comp s.injective, fun i b => (h.cont i b).comp s.continuous,
    fun ρ hρ => s.isCompact_preimage.2 (h.proper ρ hρ), fun ρ hρ U hU t => s.surjective.exists.1 (h.near ρ hρ U hU t)⟩

theorem prod {E : Disc p κ Y} {f' : κ → Y → ℂ_[p]} {v' : V' → Y} (h : D.IsZeros f v) (h' : E.IsZeros f' v') :
    (D.prod E).IsZeros (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (Prod.map v v') where
  mem := Sum.rec (fun i => isMor_fst.comp_mem (h.mem i)) fun i => isMor_snd.comp_mem (h'.mem i)
  zero := Sum.rec (fun i a => h.zero i a.1) fun i a => h'.zero i a.2
  inj := h.inj.prodMap h'.inj
  cont := Sum.rec (fun i b => (h.cont i b).fst') fun i b => (h'.cont i b).snd'
  proper ρ hρ := by simp only [ReciprocityFractions.rad_prod_le]; exact (h.proper ρ hρ).prod (h'.proper ρ hρ)
  near ρ hρ U hU t := by
    simp only [ReciprocityFractions.rad_prod_le, eventually_and] at hU
    obtain ⟨a, ha⟩ := h.near ρ hρ (U.map Prod.fst) hU.1 fun i => t (.inl i)
    obtain ⟨b, hb⟩ := h'.near ρ hρ (U.map Prod.snd) hU.2 fun i => t (.inr i)
    exact ⟨(a, b), Sum.rec ha hb⟩

theorem exists_pow_mem (hv : D.IsZeros f v) (hP : D.IsSys P) (hg : g ∈ D.hol)
    (h : ∀ a, (∀ i, P i (v a) = 0) → ‖g (v a)‖ < 1) :
    ∃ n : ℕ, ∃ r ∈ D.int, g ^ n - (p : ℂ_[p]) • r ∈ D.ideal f ⊔ D.ideal P :=
  let ⟨n, h⟩ := ReciprocityFractions.pow_mem_pos hv hP hg h; ⟨n + 1, h⟩
end IsZeros
end ArtinSoluble.C.Rec.Disc
