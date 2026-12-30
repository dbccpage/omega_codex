import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.TeichmullerFunctions
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.WittRigidity
open CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n]
  {A : Type} [AddCommGroup A] (h : A →+ n → Af k)

structure Sm : Prop where
  fin : ∀ m, (range fun t => pr X m (h t)).Finite
  kind : (∀ t, h t ∈ zeroAt (X.connᶜ ∪ X.mixed)) ∨ (∀ t, h t ∈ zeroAt X.conn) ∧ ∀ m t, p • pr X m (h t) = 0 → pr X m (h t) = 0

structure IsTranslationStableTube (U : Set (n → Af k)) : Prop where
  tube : X.IsTube U
  add : ∀ x ∈ U, ∀ t, x + h t ∈ U

def part (χ : AddChar A ℂ_[p]) (x : n → Af k) : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := coef χ ∘ₗ LinearMap.funLeft _ _ (x + h ·)

def Spec (I : Finset (AddChar A ℂ_[p])) (U : Set (n → Af k)) (F : (n → Af k) → ℂ_[p]) : Prop :=
  ∀ (J : Type) [Fintype J] (c : J → ℂ) (t : J → A), (∀ χ ∈ I, ∑ j, X.ι (c j) * χ (t j) = 0) →
    ∀ x ∈ X.core U, ∑ j, X.ι (c j) * F (x + h (t j)) = 0

variable {X h} {U U' : Set (n → Af k)} {F G : (n → Af k) → ℂ_[p]} {x : n → Af k} {r ε : ℝ} {I : Finset (AddChar A ℂ_[p])}

theorem IsTranslationStableTube.inter (a : IsTranslationStableTube X h U) (b : IsTranslationStableTube X h U') : IsTranslationStableTube X h (U ∩ U') := ⟨a.1.inter b.1, fun x hx t => ⟨a.2 x hx.1 t, b.2 x hx.2 t⟩⟩

theorem alg_mono (a : Alg X U F) (s : U' ⊆ U) : Alg X U' F :=
  let ⟨L, hL, c, G, r, l, e⟩ := a; ⟨L, hL, c, G, r, s.trans l, fun x hx => e x (s hx)⟩

theorem IsTranslationStableTube.alg (u : IsTranslationStableTube X h U) (a : Alg X U G) (t : A) : Alg X U fun x => G (x + h t) := by
  obtain ⟨m, hm, H, o, f, hf, g, hg, e⟩ := exists_regAt a
  obtain ⟨y, (hy : pr X m _ = _)⟩ := (dense_co (X := X)).mem_nhds ((isLocallyConstant_levelProj X m).eventually_eq (h t))
  refine (mor_add y).alg (up hm o hf hg (U := {x | IsUnitAtTorsionPoint g (pr X m x)}) fun x hx => ⟨hx, rfl⟩).2 fun x hx => ?_
  rw [mem_setOf_eq, map_add, hy, ← map_add]; exact e _ (u.2 x hx t)

theorem approx_core (u : X.IsTube U) (hF : X.IsLimit (X.core U) F) (e : 0 < ε) : ∃ G, Alg X U G ∧ ∀ y ∈ X.core U, ‖F y - G y‖ ≤ ε :=
  let ⟨_, a, b, _⟩ := of_core u hF; (limit_iff.1 a ε e).imp fun _ c => ⟨c.1, fun y hy => b hy ▸ c.2 y hy.1⟩

theorem of_graph {K V : Type} [Field K] [AddCommGroup V] [Module K V] (Γ : Submodule K (V × K)) (h : ∀ c, (0, c) ∈ Γ → c = 0) :
    ∃ g : V →ₗ[K] K, ∀ v c, (v, c) ∈ Γ → g v = c := by
  obtain ⟨g, hg⟩ := (LinearMap.fst K V K ∘ₗ Γ.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 (by
    rintro ⟨⟨v, c⟩, m⟩ (rfl : v = 0); exact Subtype.ext (Prod.ext rfl (h c m))))
  exact ⟨LinearMap.snd K V K ∘ₗ Γ.subtype ∘ₗ g, fun v c m => congrArg (·.1.2) (LinearMap.congr_fun hg ⟨_, m⟩)⟩

theorem root_far {ζ : ℂ_[p]} (o : IsOfFinOrder ζ) (l : ‖ζ - 1‖ < ‖(p : ℂ_[p])‖) : ζ = 1 := by
  obtain ⟨m, m0, e⟩ := o.exists_pow_eq_one
  induction m using induction_on_primes generalizing ζ with
  | zero => omega
  | one => simpa using e
  | prime_mul q m hq ih =>
    have near (j : ℕ) : ‖ζ ^ j - 1‖ ≤ ‖ζ - 1‖ := by simpa using C.Rec.LF.norm_pow_sub_le o.norm_eq_one.le norm_one.le j
    have e := ih o.pow ((near q).trans_lt l) (Nat.pos_of_mul_pos_left m0) (by rwa [← pow_mul])
    by_contra ne
    have : ‖(q : ℂ_[p])‖ < ‖(p : ℂ_[p])‖ := by simpa [geom_sum_eq ne, e] using (padicComplex_norm_sum_le₂ (s := .range q) (norm_nonneg _) near).trans_lt l
    have d := this.trans (small_p p).lt
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_lt_one_iff, Nat.prime_dvd_prime_iff_eq hp.out hq] at d
    subst d; exact this.false

theorem exists_killer (hI : ∀ χ ∈ I, ∀ t, IsOfFinOrder (χ t) ∧ ∃ c, X.ι c = χ t) {η : AddChar A ℂ_[p]} (o : ∀ t, IsOfFinOrder (η t))
    (ni : η ∉ I) : ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (t : J → A), (∀ χ ∈ I, ∑ j, X.ι (c j) * χ (t j) = 0) ∧
      ‖(p : ℂ_[p])‖ ^ I.card ≤ ‖∑ j, X.ι (c j) * η (t j)‖ ∧ ∀ j, ‖X.ι (c j)‖ ≤ 1 := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, 1, 0, by simp⟩
  | cons χ I _ ih =>
    rw [Finset.forall_mem_cons] at hI; rw [Finset.mem_cons, not_or] at ni
    obtain ⟨J, _, c, t, z, l, c1⟩ := ih hI.2 ni.2
    obtain ⟨s, ne⟩ := DFunLike.ne_iff.1 ni.1
    obtain ⟨o', d, hd⟩ := hI.1 s
    have e (ξ : AddChar A ℂ_[p]) : ∑ j : J ⊕ J, X.ι (j.elim c (-d * c ·)) * ξ (j.elim (s + t ·) t) = (∑ j, X.ι (c j) * ξ (t j)) * (ξ s - χ s) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp [ξ.map_add_eq_mul, hd]; ring
    refine ⟨J ⊕ J, inferInstance, Sum.elim c (-d * c ·), Sum.elim (s + t ·) t, ?_⟩
    simp only [e, Finset.forall_mem_cons, Finset.card_cons, pow_succ, norm_mul]
    refine ⟨⟨by simp, fun ξ m => by simp [z ξ m]⟩, mul_le_mul l (not_lt.1 fun lt => ne ?_) (norm_nonneg _) (norm_nonneg _),
      by simpa [hd, o'.norm_eq_one]⟩
    have := (o s).mul (hI.1 (-s)).1
    rw [χ.map_neg_eq_inv, ← div_eq_mul_inv] at this
    exact eq_of_div_eq_one (root_far this (by rwa [div_sub_one (χ.val_isUnit s).ne_zero, norm_div, o'.norm_eq_one, div_one]))

theorem four_sum {R} {φ : A → ℂ_[p]} (f : φ ∈ Four A R) :
    (∀ χ : AddChar A ℂ_[p], (¬ ∀ t, IsOfFinOrder (χ t)) → coef χ φ = 0) ∧ ∀ᶠ I in atTop, φ 0 = ∑ χ ∈ I, coef χ φ := by
  refine four_ind f (fun c _ η o => ⟨fun χ n => ?_, ?_⟩) fun _ _ a b => ⟨fun χ n => by simp [a.1 χ n, b.1 χ n], ?_⟩
  · rw [map_smul, coef_char, if_neg (by rintro rfl; exact n o), smul_zero]
  · filter_upwards [eventually_ge_atTop {η}] with I m
    rw [Finset.sum_eq_single_of_mem η (by simpa using m) fun χ _ ne => by simp [coef_char, ne.symm]]; simp [coef_char]
  · filter_upwards [a.2, b.2] with I a b; simp only [map_add, Finset.sum_add_distrib, ← a, ← b, Pi.add_apply]

namespace Sm
variable (S : Sm X h)
include S

theorem core (u : IsTranslationStableTube X h U) (hx : x ∈ X.core U) (t) : x + h t ∈ X.core U := ⟨u.2 x hx.1 t, fun i w hw =>
  show x i w + h t i w = 0 by rw [hx.2 i w hw, zero_add]; exact S.kind.elim (· t i w (.inr hw)) (·.1 t i w hw.1)⟩

theorem factor (u : IsTranslationStableTube X h U) (a : Alg X U G) : ∃ (Q : Type) (_ : Fintype Q) (s : Q → A) (δ : Q → A → ℂ_[p]), (∀ q, δ q ∈ Four A ⊤) ∧
    ((∀ m t, p • pr X m (h t) = 0 → pr X m (h t) = 0) → ∀ q, δ q ∈ Four A (Witt p)) ∧
    ∀ x ∈ U, (fun t => G (x + h t)) = ∑ q, G (x + h (s q)) • δ q := by
  classical
  obtain ⟨m, -, _, -, f, -, g, -, e⟩ := exists_regAt a
  let π := (pr X m).comp h
  have : Fintype π.range := (S.fin m).fintype
  choose s hs using fun q : π.range => (q.2 : ∃ t, pr X m (h t) = q)
  refine ⟨π.range, inferInstance, s, fun q => (fun a => if a = q then 1 else 0) ∘ π.rangeRestrict,
    fun q => four_comp (four_of_sum X.ι fun _ => Subring.mem_top _) _, fun t q => four_comp (four_of_sum X.ι fun χ => ?_) _, fun x hx => funext fun t => ?_⟩
  · have nd : ¬ p ∣ Fintype.card π.range := fun d => by
      obtain ⟨q, o⟩ := exists_prime_addOrderOf_dvd_card p d
      have z := congrArg Subtype.val (addOrderOf_dvd_iff_nsmul_eq_zero.1 o.dvd)
      obtain rfl : q = 0 := by obtain ⟨_, a, rfl⟩ := q; exact Subtype.ext (t m a z)
      exact hp.out.ne_one (o.symm.trans addOrderOf_zero)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, div_eq_mul_inv]
    exact mul_mem (root_mem_witt nd (by rw [← map_pow, ← χ.map_nsmul_eq_pow, card_nsmul_eq_zero]; simp)) (witt_inv nd)
  · simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [(e _ (u.2 x hx _)).2, (e _ (u.2 x hx _)).2, map_add, map_add, show pr X m (h (s _)) = _ from hs _]; rfl

theorem four (u : IsTranslationStableTube X h U) (a : Alg X U G) (hx : x ∈ U) : (fun t => G (x + h t)) ∈ Four A ⊤ := by
  obtain ⟨Q, _, s, δ, m, -, e⟩ := S.factor u a
  rw [e x hx]; exact sum_mem fun q _ => mul_mem (four_const (Subring.mem_top (G _))) (m q)

theorem part_eq (u : IsTranslationStableTube X h U) (a : Alg X U G) (χ) : ∃ (Q : Type) (_ : Fintype Q) (s : Q → A) (c : Q → ℂ_[p]),
    ((∀ m t, p • pr X m (h t) = 0 → pr X m (h t) = 0) → ∀ q, c q ∈ Witt p) ∧ ∀ x ∈ U, part h χ x G = ∑ q, G (x + h (s q)) * c q :=
  let ⟨Q, i, s, _, _, w, e⟩ := S.factor u a
  ⟨Q, i, s, _, fun t q => coef_mem (w t q) χ, fun x hx => (congrArg (coef χ) (e x hx)).trans (by simp)⟩

theorem part_add (u : IsTranslationStableTube X h U) (a : Alg X U G) (hx : x ∈ U) (χ t) : part h χ (x + h t) G = χ t * part h χ x G :=
  Eq.trans (congrArg (coef χ) (by ext; simp [add_assoc])) (coef_translate (S.four u a hx) χ t)

theorem part_le (u : IsTranslationStableTube X h U) (a : Alg X U G) (l : ∀ x ∈ X.core U, ‖G x‖ ≤ r) (hx : x ∈ U) (χ) : ‖part h χ x G‖ ≤ r := by
  have l := le_of_core u.1 a.limit l
  have r0 := (norm_nonneg _).trans (l x hx)
  obtain M | ⟨-, t⟩ := S.kind; swap
  · obtain ⟨Q, _, s, c, w, e⟩ := S.part_eq u a χ
    rw [e x hx]; exact padicComplex_norm_sum_le₂ r0 fun q => nmul (l _ (u.2 x hx _)) (witt_le (w t q))
  obtain ⟨m₀, h₀, H, o, θ, hθ, eU⟩ := tube_eq u.1
  obtain ⟨m, hm, a⟩ := exists_regAt a
  have m0 := mul_ne_zero h₀ hm
  obtain ⟨H', o', f, hf, g, hg, e⟩ := a.mono (dvd_mul_left m m₀) m0
  have eU := eU m hm
  have nm (x hx) := (congrArg norm (e x hx).2).trans ((e x hx).1.norm_rat _)
  have bd := bound (o.nsmul (pow_ne_zero 2 hm)) o' (comp_nsmul_mem_NI hθ m) hf ((eU _).1 hx)
    ((levelProj_surjective X m0).forall.2 fun x u => (nm x ((eU x).2 u)).ge.trans (l x ((eU x).2 u)))
  obtain ⟨b, hb, _, φ, hφ⟩ := Mult.exists_ker ⟨M, S.fin⟩ (m₀ * m)
  have := congrArg (coef χ ∘ₗ LinearMap.funLeft _ _ φ) (inversion X.ι fun t : Ker X n b => X.ι (rat f g (pr X (m₀ * m) x + t)))
  have : part h χ x G = _ := Eq.trans (congrArg (coef χ) (funext fun t => (e _ (u.2 x hx t)).2.trans (by rw [map_add, hφ]; rfl))) this
  rw [this, map_sum]
  refine padicComplex_norm_sum_le₂ r0 fun η => ?_
  obtain ⟨z, hz, le⟩ := trace_max hb o' hf hg (e x hx).1 η
  rw [map_smul, smul_eq_mul]
  exact nmul (by simpa using le.trans (bd z (Good.two_le hz)))
    ((congrArg norm (coef_char χ ((X.ι.toMonoidHom.compAddChar η⁻¹).compAddMonoidHom φ))).trans_le (by split_ifs <;> simp))

theorem exists_proj (χ x) : ∃ e : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ {U F G ε}, IsTranslationStableTube X h U → x ∈ U → X.IsLimit (X.core U) F → 0 < ε →
    Alg X U G → (∀ y ∈ X.core U, ‖F y - G y‖ ≤ ε) → ‖e F - part h χ x G‖ ≤ ε := by
  by_cases ex : ∃ U, IsTranslationStableTube X h U ∧ x ∈ U; swap
  · exact ⟨0, fun u hx => (ex ⟨_, u, hx⟩).elim⟩
  let Ap (F : (n → Af k) → ℂ_[p]) (ε : ℝ) (G) := ∃ U, IsTranslationStableTube X h U ∧ x ∈ U ∧ Alg X U G ∧ ∀ y ∈ X.core U, ‖F y - G y‖ ≤ ε
  have zero {ε} (e : 0 < ε) : Ap 0 ε 0 := ex.imp fun U u => ⟨u.1, u.2, (algebraicFunctionRing u.1.1).zero_mem, by simp [e.le]⟩
  have cmp {F ε G G'} : Ap F ε G → Ap F ε G' → ‖part h χ x G - part h χ x G'‖ ≤ ε := fun ⟨U, u, m, a, l⟩ ⟨U', u', m', a', l'⟩ => by
    rw [← map_sub]
    exact S.part_le (u.inter u') ((algebraicFunctionRing (u.inter u').1).sub_mem (alg_mono a inter_subset_left) (alg_mono a' inter_subset_right))
      (fun y hy => ntr (norm_sub_le_symm₂ (l y ⟨hy.1.1, hy.2⟩)) (l' y ⟨hy.1.2, hy.2⟩)) ⟨m, m'⟩ χ
  let Γ : Submodule ℂ_[p] (((n → Af k) → ℂ_[p]) × ℂ_[p]) :=
    { carrier := {v | ∀ ε > 0, ∃ G, Ap v.1 ε G ∧ ‖v.2 - part h χ x G‖ ≤ ε}
      zero_mem' ε e := ⟨0, zero e, by simp [e.le]⟩
      add_mem' {v w} hv hw ε e := by
        obtain ⟨G, ⟨U, u, m, a, l⟩, c⟩ := hv ε e
        obtain ⟨G', ⟨U', u', m', a', l'⟩, c'⟩ := hw ε e
        refine ⟨G + G', ⟨_, u.inter u', ⟨m, m'⟩, ((alg_mono a inter_subset_left).both (alg_mono a' inter_subset_right)).1, fun y hy => ?_⟩, ?_⟩
        · simpa [add_sub_add_comm] using padicComplex_norm_add_le₄ (l y ⟨hy.1.1, hy.2⟩) (l' y ⟨hy.1.2, hy.2⟩)
        · simpa [add_sub_add_comm] using padicComplex_norm_add_le₄ c c'
      smul_mem' c v hv ε e := by
        obtain ⟨δ, d0, d1⟩ := exists_pos_mul_lt e ‖c‖
        obtain ⟨G, ⟨U, u, m, a, l⟩, l'⟩ := hv δ d0
        obtain ⟨r, hr⟩ := a.limit.bounded
        obtain ⟨η, e0, e1⟩ := exists_pos_mul_lt e r
        obtain ⟨b, hb⟩ := dense_ι X c e0
        have key {y z : ℂ_[p]} (l : ‖y - z‖ ≤ δ) (hz : ‖z‖ ≤ r) : ‖c * y - X.ι b * z‖ ≤ ε := by
          refine norm_le_of_eq_of_le (padicComplex_norm_add_le₄ ((norm_mul_le_of_le le_rfl l).trans d1.le) ((norm_mul_le_of_le hz hb).trans e1.le)) ?_; ring
        exact ⟨X.ι b • G, ⟨U, u, m, ((Alg.const u.1 b).both a).2, fun y hy => key (l y hy) (hr y hy.1)⟩, by
          rw [map_smul]; exact key l' (S.part_le u a (fun y hy => hr y hy.1) m χ)⟩ }
  obtain ⟨g, hg⟩ := of_graph Γ fun c hc => eq_of_le fun ε e => let ⟨G, a, l⟩ := hc ε e; by simpa using ntr l (cmp a (zero e))
  refine ⟨g, @fun U F G ε u hx hF e a l => ?_⟩
  choose! P hP lP using fun ε => approx_core (ε := ε) u.1 hF
  have ev {ε G} (e : 0 < ε) (a : Ap F ε G) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖part h χ x (P δ) - part h χ x G‖ ≤ ε := by
    filter_upwards [Ioc_mem_nhdsGT e] with δ d using cmp ⟨U, u, hx, hP δ d.1, fun y hy => (lP δ d.1 y hy).trans d.2⟩ a
  have ap {ε} (e : 0 < ε) : Ap F ε (P ε) := ⟨U, u, hx, hP ε e, lP ε e⟩
  obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun δ => part h χ x (P δ)) (𝓝[>] 0) (𝓝 c) := ⟨_, converges fun ε e => ⟨_, ev e (ap e)⟩⟩
  rw [hg F c fun ε e => ⟨_, ap e, le_of_tendsto (hc.sub_const _).norm (ev e (ap e))⟩]
  exact le_of_tendsto (hc.sub_const _).norm (ev e ⟨U, u, hx, a, l⟩)

def proj (χ : AddChar A ℂ_[p]) : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] (n → Af k) → ℂ_[p] := .pi fun x => (S.exists_proj χ x).choose

variable (u : IsTranslationStableTube X h U) (hF : X.IsLimit (X.core U) F) (χ : AddChar A ℂ_[p])
include u hF

theorem proj_near (e : 0 < ε) (a : Alg X U G) (l : ∀ y ∈ X.core U, ‖F y - G y‖ ≤ ε) (hx : x ∈ U) : ‖S.proj χ F x - part h χ x G‖ ≤ ε :=
  (S.exists_proj χ x).choose_spec u hx hF e a l

theorem proj_lim : X.IsLimit U (S.proj χ F) := lim_closed fun ε e => by
  obtain ⟨G, a, l⟩ := approx_core u.1 hF e
  obtain ⟨Q, _, s, c, -, q⟩ := S.part_eq u a χ
  exact ⟨∑ q, c q • fun x => G (x + h (s q)), (lims u.1).sum_mem fun q _ => (lims u.1).smul_mem (u.alg a _).limit _,
    fun x hx => by simpa [q x hx, mul_comm] using S.proj_near u hF χ e a l hx⟩

theorem proj_le (b : ∀ y ∈ X.core U, ‖F y‖ ≤ r) (hx : x ∈ U) : ‖S.proj χ F x‖ ≤ r := by
  refine le_of_core u.1 (S.proj_lim u hF χ) (fun x hx => le_of_forall_gt_imp_ge_of_dense fun ε lt => ?_) x hx
  have e := ((norm_nonneg _).trans (b x hx)).trans_lt lt
  obtain ⟨G, a, l⟩ := approx_core u.1 hF e
  exact nle (S.proj_near u hF χ e a l hx.1) (S.part_le u a (fun y hy => nle (norm_sub_le_symm₂ (l y hy)) ((b y hy).trans lt.le)) hx.1 χ)

theorem proj_add (hx : x ∈ U) {t} (o : IsOfFinOrder (χ t)) : S.proj χ F (x + h t) = χ t * S.proj χ F x := eq_of_le fun ε e => by
  obtain ⟨G, a, l⟩ := approx_core u.1 hF e
  refine ntr (S.proj_near u hF χ e a l (u.2 x hx t)) ?_
  rw [S.part_add u a hx, ← mul_sub, mul_comm]; exact nmul (norm_sub_le_symm₂ (S.proj_near u hF χ e a l hx)) o.norm_eq_one.le

theorem proj_witt (w : ∀ x ∈ U ∩ zeroAt X.conn, F x ∈ Witt p) (hx : x ∈ U ∩ zeroAt X.conn) : S.proj χ F x ∈ Witt p := by
  refine mem_witt_of fun ε e => ?_
  obtain M | ⟨et, t⟩ := S.kind; swap
  · obtain ⟨G, a, l⟩ := approx_core u.1 hF e
    obtain ⟨Q, _, s, c, hc, q⟩ := S.part_eq u a χ
    have m (t) : x + h t ∈ U ∩ zeroAt X.conn := ⟨u.2 x hx.1 t, fun i w hw => show x i w + h t i w = 0 by rw [hx.2 i w hw, et t i w hw, add_zero]⟩
    refine ⟨∑ q, F (x + h (s q)) * c q, sum_mem fun q _ => mul_mem (w _ (m _)) (hc t q), ntr (S.proj_near u hF χ e a l hx.1) ?_⟩
    simp only [q x hx.1, ← Finset.sum_sub_distrib, ← sub_mul]
    exact padicComplex_norm_sum_le₂ e.le fun q => nmul (norm_sub_le_symm₂ (l _ (etale_core (m _)))) (witt_le (hc t q))
  have sp := small_p p
  obtain ⟨F', hF', eq, -⟩ := of_core u.1 hF
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one e sp.lt
  have := S.proj_le u (hF.add (to_core ((lims u.1).neg_mem hF'))) χ (r := ε) (fun y hy => by simp [eq hy, e.le]) hx.1
  rw [← sub_eq_add_neg, map_sub] at this
  refine Exists.imp (p := fun w => w ∈ Witt p ∧ ‖S.proj χ F' x - w‖ ≤ ‖(p : ℂ_[p])‖ ^ j) (fun w h => ⟨h.1, ntr this (h.2.trans hj.le)⟩) ?_
  replace w (x hx) : F' x ∈ Witt p := eq (etale_core hx) ▸ w x hx
  clear this hj eq
  induction j generalizing F' with
  | zero => exact ⟨0, zero_mem _, by
      simpa using S.proj_le u (to_core hF') χ (fun y hy => le_of_etale u.1 hF' (fun x hx => witt_le (w x hx)) y hy.1) hx.1⟩
  | succ j ih =>
    obtain ⟨T, hT, δ, d1, l⟩ := teich u.1 hF' (le_of_etale u.1 hF' fun x hx => witt_le (w x hx))
    obtain ⟨a, ha, la⟩ := ih ((p : ℂ_[p])⁻¹ • (F' - T 0)) ((lims u.1).smul_mem ((lims u.1).sub_mem hF' (hT.lim 0)) _)
      fun x hx => witt_div (sub_mem (w x hx) ((hT.sec u.1 0).2 x hx)) ((l x hx.1).trans_lt d1)
    obtain ⟨ϖ, G, le, wg, hG, c⟩ := hT.approx 0 _ (pow_pos sp.pos (j + 1))
    obtain ⟨b, hb, lb⟩ := (wg x hx A h ⟨M, S.fin⟩).coef χ
    refine ⟨b + a * p, add_mem hb (mul_mem ha (natCast_mem _ p)), ?_⟩
    refine norm_le_of_eq_of_le (padicComplex_norm_add_le₄ (ntr (S.proj_near u (to_core (hT.lim 0)) χ (pow_pos sp.pos _) hG (fun y hy => c y hy.1) hx.1) (lb.trans le))
      ((norm_mul_le_of_le la le_rfl).trans (pow_succ _ _).ge)) ?_
    have := sp.ne
    simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring

theorem sum_proj (hI : ∀ χ ∈ I, ∀ t, IsOfFinOrder (χ t) ∧ ∃ c, X.ι c = χ t) (sp : Spec X h I U F) (hx : x ∈ X.core U) :
    ∑ χ ∈ I, S.proj χ F x = F x := eq_of_le fun ε e => by
  classical
  have pos := pow_pos (small_p p).pos I.card
  obtain ⟨G, a, l⟩ := approx_core u.1 hF (mul_pos pos e)
  have l' (y hy) := (l y hy).trans (mul_le_of_le_one_left e.le (pow_le_one₀ (norm_nonneg _) (small_p p).lt.le))
  obtain ⟨z, ev⟩ := four_sum (S.four u a hx.1)
  obtain ⟨I', (q : G (x + h 0) = ∑ χ ∈ I', part h χ x G), (le : I ⊆ I')⟩ := (ev.and (eventually_ge_atTop I)).exists
  rw [map_zero, add_zero] at q
  refine ntr (y := ∑ χ ∈ I, part h χ x G) ?_ (norm_sub_le_symm₂ (ntr (l' x hx) ?_))
  · rw [← Finset.sum_sub_distrib]; exact padicComplex_norm_sum_le₂ e.le fun χ => S.proj_near u hF χ e a l' hx.1
  rw [q, ← Finset.sum_sdiff_eq_sub le]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e.le fun η m => ?_
  by_cases o : ∀ t, IsOfFinOrder (η t); swap
  · rw [show part h η x G = 0 from z η o]; simp [e.le]
  obtain ⟨J, _, c, t, kill, big, c1⟩ := exists_killer hI o (Finset.mem_sdiff.1 m).2
  have := S.part_le u (G := ∑ j, X.ι (c j) • fun y => G (y + h (t j))) (r := ‖(p : ℂ_[p])‖ ^ I.card * ε)
    ((algebraicFunctionRing u.1).sum_mem fun j _ => ((Alg.const u.1 (c j)).both (u.alg a (t j))).2) (fun y hy => by
      simpa [mul_comm _ (X.ι _), mul_sub, sp J c t kill y hy] using
        padicComplex_norm_sum_le₂ (s := .univ) (mul_pos pos e).le fun j => nmul (l _ (S.core u hy (t j))) (c1 j)) hx.1 η
  have tr (t) : part h η x (fun y => G (y + h t)) = η t * part h η x G :=
    Eq.trans (congrArg (coef η) (funext fun s => congrArg G (add_right_comm x (h s) (h t)))) (S.part_add u a hx.1 η t)
  simp only [map_sum, map_smul, tr, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, norm_mul] at this
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right big (norm_nonneg _)).trans this) pos

end Sm

variable (S : Smoothing k n)

def grp : AddSubgroup (n → Af k) where
  carrier := S.trans
  zero_mem' := ⟨fun _ _ _ => rfl, S.Λ.zero_mem⟩
  neg_mem' a := ⟨neg_zeroAt a.1, S.Λ.neg_mem a.2⟩
  add_mem' {s t} a b := ⟨fun i w hw => show s i w + t i w = 0 by rw [a.1 i w hw, b.1 i w hw, add_zero], S.Λ.add_mem a.2 b.2⟩

variable (X) in
def chr (y : n → Af k) : AddChar (grp S) ℂ_[p] := ⟨fun t => X.ι (psi k (y ⬝ᵥ t.1)), by simp, by simp [AddChar.map_add_eq_mul]⟩

theorem chr_apply (y t) : chr X S y t = X.ι (psi k (y ⬝ᵥ t.1)) := congrFun (AddChar.coe_mk _ _ _) t

theorem character_isOfFinOrder_and_mem_range (y t) : IsOfFinOrder (chr X S y t) ∧ ∃ c, X.ι c = chr X S y t := by
  refine ⟨X.ι.toMonoidHom.isOfFinOrder (x := psi k (y ⬝ᵥ t.1)) ?_, _, rfl⟩
  obtain ⟨a, (e : psi k _ = _)⟩ := denseRange_algebraMap.mem_nhds (psi_const.eventually_eq (y ⬝ᵥ t.1))
  rw [← e, psi_algebraMap, ← mul_neg, ← Rat.cast_neg]
  exact (Complex.isPrimitiveRoot_exp_rat _).isOfFinOrder (Rat.den_ne_zero _)

variable {S}

theorem isTameOrMultiplicative_of_mem (hS : S.Good X) (m : ∀ t, h t ∈ S.trans) : Sm X h := by
  refine ⟨fun j => ?_, ?_⟩
  · have := isCompact_iff_compactSpace.1 (compact_trans hS)
    exact ((isLocallyConstant_levelProj X j).comp_continuous (f := fun t : S.trans => t.1) continuous_subtype_val).range_finite.subset
      (range_subset_iff.2 fun t => ⟨⟨_, m t⟩, rfl⟩)
  by_cases c : S.w ∈ X.conn
  · exact .inl fun t i w hw => (m t).1 i w (by rintro rfl; exact hw.elim (· c) fun ⟨_, σ, a, b⟩ => hS.mult σ a b)
  refine .inr ⟨fun t i w hw => (m t).1 i w (by rintro rfl; exact c hw), fun j t z => off_eq_zero (S := {S.w}) ?_ (levelProj_mem_off_of_mem_zeroAt X (m t).1 j)⟩
  rintro _ rfl
  refine ⟨p, fun hp => ?_, by rwa [Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨σ, hσ⟩ := (exists_induces X.ι S.w).2 hp
  exact hS.mult σ (fun m => c ⟨σ, m, hσ⟩) hσ

theorem finite_chr (hS : S.Good X) : (chr X S '' {y | (fun i => y i S.w) ∈ S.Y}).Finite := by
  classical
  have lc : IsLocallyConstant (chr X S) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    have := (psi_const.comp_continuous (f := fun v : (n → Af k) × (n → Af k) => v.1 ⬝ᵥ v.2) (by fun_prop)).prodMk
      (psi_const.comp_continuous (f := fun v : (n → Af k) × (n → Af k) => y ⬝ᵥ v.2) (by fun_prop)) {v | v.1 = v.2}
    filter_upwards [(compact_trans hS).eventually_forall_of_forall_eventually (x₀ := y) (P := fun z t => psi k (z ⬝ᵥ t) = psi k (y ⬝ᵥ t))
      fun t _ => this.mem_nhds rfl] with z hz using DFunLike.ext _ _ fun t => congrArg X.ι (hz t t.2)
  obtain ⟨s, c, e⟩ : ∃ s : S.w.adicCompletion k → Af k, Continuous s ∧ ∀ a, s a S.w = a := by
    have le : cofinite ≤ 𝓟 ({S.w}ᶜ : Set (Pl k)) := by simp
    let f (a : S.w.adicCompletion k) : RestrictedProduct (fun w : Pl k => w.adicCompletion k) (fun w => w.adicCompletionIntegers k) (𝓟 {S.w}ᶜ) :=
      ⟨Pi.single S.w a, eventually_principal.2 fun w hw => by rw [Pi.single_eq_of_ne hw]; exact zero_mem _⟩
    exact ⟨_, (RestrictedProduct.continuous_inclusion le).comp (f := f) (RestrictedProduct.continuous_rng_of_principal.2
      (continuous_single (A := fun w : Pl k => w.adicCompletion k) S.w)), Pi.single_eq_same (M := fun w : Pl k => w.adicCompletion k) S.w⟩
  have := isCompact_iff_compactSpace.1 hS.Y_compact
  refine (lc.comp_continuous (f := fun (y : S.Y) i => s (y.1 i))
    (continuous_pi fun i => c.comp ((continuous_apply i).comp continuous_subtype_val))).range_finite.subset ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨⟨_, hy⟩, DFunLike.ext _ _ fun t => congrArg (fun a => X.ι (psi k a)) (Finset.sum_congr rfl fun i _ => DFunLike.ext _ _ fun w => ?_)⟩
  show s (y i S.w) w * t.1 i w = y i w * t.1 i w
  obtain rfl | ne := eq_or_ne w S.w
  · rw [e]
  · rw [t.2.1 i w ne, mul_zero, mul_zero]

theorem projector (hS : S.Good X) : ∃ e : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] (n → Af k) → ℂ_[p], ∀ U, X.IsTube U → S.Stable U →
    ∀ R, R = Witt p ∨ R = ⊤ → ∀ F ∈ X.sec R U, e F ∈ X.sec R U ∧ X.HasSpec S U (e F) ∧
      (X.HasSpec S U F → EqOn (e F) F (X.core U)) ∧ ∀ r, (∀ x ∈ X.core U, ‖F x‖ ≤ r) → ∀ x ∈ X.core U, ‖e F x‖ ≤ r := by
  have M : Sm X (-(grp S).subtype) := isTameOrMultiplicative_of_mem hS fun t => (-t).2
  obtain ⟨I, hI⟩ := (finite_chr hS).exists_finset
  refine ⟨∑ χ ∈ I, M.proj χ, fun U hU st R hR F hF => ?_⟩
  have u : IsTranslationStableTube X (-(grp S).subtype) U := ⟨hU, fun x hx t => st x hx _ (-t).2⟩
  have sub (x) (t : grp S) : x + (-(grp S).subtype) t = x - t := (sub_eq_add_neg _ _).symm
  rw [LinearMap.sum_apply]
  refine ⟨⟨to_core ((lims hU).sum_mem fun χ _ => M.proj_lim u hF.1 χ), fun x hx => ?_⟩, fun ν hν x hx => ?_, fun sp x hx => ?_, fun r b x hx => ?_⟩
    <;> simp only [Finset.sum_apply, Finset.mul_sum]
  · obtain rfl | rfl := hR
    exacts [sum_mem fun χ _ => M.proj_witt u hF.1 χ hF.2 hx, trivial]
  · rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ m => ?_
    obtain ⟨y, hy, rfl⟩ := (hI χ).1 m
    rw [← zero_mul (M.proj (chr X S y) F x), ← map_zero X.ι, ← hν.2 y hy, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := M.proj_add u hF.1 _ hx.1 (character_isOfFinOrder_and_mem_range (X := X) S y ⟨t, hν.1 t ht⟩).1
    rw [sub, chr_apply] at this
    rw [map_mul, mul_assoc]; exact congrArg _ this
  · refine M.sum_proj u hF.1 (fun χ m => by obtain ⟨y, -, rfl⟩ := (hI χ).1 m; exact character_isOfFinOrder_and_mem_range S y) (fun J _ c t z x hx => ?_) hx
    let ν := ∑ j, Finsupp.single (t j).1 (c j)
    have ev (f : (n → Af k) → ℂ_[p]) : ∑ s ∈ ν.support, X.ι (ν s) * f s = ∑ j, X.ι (c j) * f (t j) := by
      rw [← Finsupp.sum.eq_1 ν fun s a => X.ι a * f s, ← Finsupp.sum_finset_sum_index] <;> simp [add_mul]
    simp only [sub]
    rw [← ev fun s => F (x - s)]
    refine sp ν ⟨fun s m => ?_, fun y hy => X.ι.injective ?_⟩ x hx
    · obtain ⟨j, -, m⟩ := Finsupp.mem_support_finset_sum s m
      rw [((Finsupp.mem_support_single _ _ _).1 m).1]; exact (t j).2
    · simp only [map_sum, map_mul, ev, map_zero]; simpa only [chr_apply] using z (chr X S y) ((hI _).2 ⟨y, hy, rfl⟩)
  · exact padicComplex_norm_sum_le₂ ((norm_nonneg _).trans (b x hx)) fun χ => M.proj_le u hF.1 χ b hx.1

theorem eigen_le (h : X.IsTube U) (hS : S.Good X) (hU : S.Stable U) {I : Type} [Fintype I]
    {y : I → n → Af k} (hy : ∀ i j, (∀ t ∈ S.trans, psi k (y i ⬝ᵥ t) = psi k (y j ⬝ᵥ t)) → i = j)
    {F : I → (n → Af k) → ℂ_[p]} (hF : ∀ j, X.IsLimit U (F j))
    (e : ∀ j, ∀ x ∈ U, ∀ t ∈ S.trans, F j (x + t) = X.ι (psi k (y j ⬝ᵥ t)) * F j x)
    (hr : ∀ x ∈ U, ‖∑ j, F j x‖ ≤ r) (j : I) : ∀ x ∈ U, ‖F j x‖ ≤ r := le_of_core h (hF j) fun x hx => by
  classical
  have M : Sm X (grp S).subtype := isTameOrMultiplicative_of_mem hS fun t => t.2
  have u : IsTranslationStableTube X (grp S).subtype U := ⟨h, fun x hx t => hU x hx _ t.2⟩
  have key (s : Finset I) (i) (m : i ∈ s) : ∑ j ∈ s, M.proj (chr X S (y j)) (F i) x = F i x := by
    rw [← M.sum_proj u (to_core (hF i)) (I := s.image fun j => chr X S (y j)) (Finset.forall_mem_image.2 fun _ _ => character_isOfFinOrder_and_mem_range S _) _ hx,
      Finset.sum_image (g := fun j => chr X S (y j)) fun i _ j _ e => hy i j fun t (ht : t ∈ grp S) => X.ι.injective (by
        simpa only [chr_apply] using DFunLike.congr_fun e (⟨t, ht⟩ : grp S))]
    intro J _ c t z x hx
    rw [← zero_mul (F i x), ← z _ (Finset.mem_image_of_mem _ m), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, chr_apply]; exact congrArg _ (e i x hx.1 _ (t j).2)
  have one (i) : M.proj (chr X S (y i)) (F i) x = F i x := by simpa using key {i} i
  have := M.proj_le u (to_core ((lims h).sum_mem (t := .univ) fun j _ => hF j)) (chr X S (y j)) (r := r) (fun x hx => by simpa using hr x hx.1) hx.1
  rwa [map_sum, Finset.sum_apply, Fintype.sum_eq_single j fun i ne => by simpa [Finset.sum_pair ne, one] using key {i, j} i, one] at this

end ArtinSoluble.Z.K.WittRigidity
