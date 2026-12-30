import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.TateTraceFormula
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
noncomputable section
open Matrix NumberField IsDedekindDomain Set
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]
  {L : Submodule ℤ (n × X.Φ → ℂ)}

theorem gd (lat : IsLat L) (e : tors L = X.M n) : Gd X.ι L := by
  refine ⟨lat, fun L lat h => ?_⟩
  replace h := h.trans e
  refine ⟨fun pol m => (X.exists_max h pol m).imp fun x ⟨⟨e, a⟩, b⟩ => ⟨⟨2 ^ e, by positivity, a⟩, h ▸ b⟩, fun {H S} pol f t => ?_, X.tube_inter h h,
    fun c _ a b => (X.isFn_iff h c).2 ⟨a, b⟩, fun c => have := X.smooth h c; c.ring.fg_iff_finiteType.2 inferInstance,
    X.nullstellensatz h, X.exists_params lat h (h ▸ zero_tors)⟩
  obtain ⟨_ | m, n, u⟩ := X.exists_unit h pol
  · simp at n
  obtain ⟨c, e, u⟩ := u (f.image (Function.invFun (emb X.Φ))).toFinset
  exact ⟨m, c, e, fun x hx => Function.invFun_eq (h.le (t hx)) ▸ u _ ((Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩)⟩

instance : Gd X.ι (stdLat X.Φ n) := gd X X.isLevel_std.lat X.isLevel_std.tors

def act (a : k) : Module.End ℂ (n × X.Φ → ℂ) := toLin' (diagonal fun b => b.2.1 a)
theorem act_apply (a : k) (z : n × X.Φ → ℂ) (b) : act X a z b = b.2.1 a * z b := by simp [act, mulVec_diagonal]
theorem act_emb (a : k) (x : n → k) : act X a (emb X.Φ x) = emb X.Φ (a • x) := by ext; simp [act_apply, emb]
theorem det_act (a : k) : (act X (n := n) a).det = ∏ b : n × X.Φ, b.2.1 a := by simp [act]
theorem act_mem (hL : X.IsLevel L) (a : 𝓞 k) (l) (h : l ∈ L) : act X a l ∈ L := by
  obtain ⟨x, rfl⟩ := hL.tors.le (mem_tors h)
  exact act_emb X a x ▸ hL.smul a x h

theorem act_iso (hL : X.IsLevel L) {a : 𝓞 k} (ha : a ≠ 0) : Iso L (L.comap ((act X a).restrictScalars ℤ)) := by
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (.span {a}))
  refine ⟨act_mem X hL a, _, (Ideal.absNorm_eq_zero_iff (I := .span {a})).not.2 (by simpa), fun z hz => ?_⟩
  generalize Ideal.absNorm (.span {a}) = m at e
  convert act_mem X hL b (act X a z) hz using 1
  ext; simp only [act_apply, ← mul_assoc, ← map_mul, e]; simp

theorem norm_int (σ : k →+* ℂ) (a : 𝓞 k) : ‖X.ι (σ a)‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral (a.isIntegral_coe.map_of_comp_eq (Int.castRingHom _) (X.ι.comp σ) (RingHom.ext_int _ _))

theorem trace_act {a : 𝓞 k} (ha : a ≠ 0) {α : Type} [Fintype α] (r : α → n → k)
    (mem : ∀ i, emb X.Φ ((a : k) • r i) ∈ stdLat X.Φ n ∧ emb X.Φ (r i) ∈ conn X.ι (stdLat X.Φ n))
    (h : ∀ y, emb X.Φ ((a : k) • y) ∈ stdLat X.Φ n → emb X.Φ y ∈ conn X.ι (stdLat X.Φ n) → ∃! i, emb X.Φ (y - r i) ∈ stdLat X.Φ n)
    {G} (aG : At X.ι (stdLat X.Φ n) 0 G) : ‖X.ι (∑ i, G (emb X.Φ (r i)))‖ ≤ ∏ b : n × X.Φ, ‖X.ι (b.2.1 a)‖ := by
  have I := act_iso X (X.isLevel_std (n := n)) ha
  simp only [← act_emb, map_sub] at mem h
  rw [← norm_prod, ← map_prod, ← det_act]
  refine trace_le (r := fun i => emb X.Φ (r i)) _ (by simp [det_act, Finset.prod_eq_zero_iff, ha]) I
    ⟨(I.parts _).1, mem, fun i j => (h _ (mem i).1 (mem i).2).unique (by simp), fun y hy => ?_⟩ G fun i => (mem i).2 G aG
  obtain ⟨y, rfl⟩ := X.isLevel_std.tors.le (conn_tors hy.2)
  exact (h y hy.1 hy.2).exists

theorem unbounded {w} (hw : w ∈ X.conn) {m : 𝓞 k} (m0 : m ≠ 0) :
    ∃ u : Unit → k, emb X.Φ u ∈ conn X.ι (stdLat X.Φ Unit) ∧ 1 < w.valuation k (m * u ()) := by
  obtain ⟨σ, hσ, ind⟩ := hw
  obtain ⟨u, hu, v⟩ : ∃ u : Unit → k, emb X.Φ u ∈ conn X.ι (stdLat X.Φ Unit) ∧ 1 < w.valuation k (u ()) := by
    obtain ⟨a, e : w.asIdeal ^ _ = Ideal.span {a}⟩ := (ClassGroup.mk0_eq_one_iff _).1
      ((map_pow ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ _).trans pow_card_eq_one)
    have mem (v : Pl k) : a ∈ v.asIdeal ↔ w = v := by
      rw [← Ideal.span_singleton_le_iff_mem, ← e, Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
      exact ⟨fun h => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top h), fun h => h ▸ le_rfl⟩
    by_contra! N
    have := trace_act X (n := Unit) (a := a) (fun z => by simp [z, w.ne_bot, Ideal.pow_eq_bot] at e) (fun _ : Unit => 0) (by simp) (fun y ⟨b, e⟩ hy => by
      have e : (b () : k) = a * y () := σ.injective (congrFun e ((), ⟨σ, hσ⟩))
      obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k (R := 𝓞 k) (y ()) fun v => by
        by_cases h : w = v
        · exact h ▸ N y hy
        have := (congrArg (v.valuation k) e).ge.trans (v.valuation_le_one _)
        rwa [map_mul, v.valuation_eq_one_iff_notMem.2 ((mem v).not.2 h), one_mul] at this
      exact ⟨(), ⟨fun _ => c, congrArg (emb X.Φ) (funext fun _ => hc.trans (sub_zero _).symm)⟩, fun _ _ => rfl⟩) (at_const (δ := 1) zero_tors (by simp))
    refine ((ind a).1 ((mem w).2 rfl)).not_ge ?_
    simpa using this.trans (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {((), ⟨σ, hσ⟩)}) (by simp) fun _ _ _ => norm_int X _ a)
  have I := act_iso X (X.isLevel_std (n := Unit)) m0
  have := I.gd X.ι
  obtain ⟨l, ⟨b, hb⟩, h⟩ := I.lift (conn_map (act X (m : k)⁻¹) (fun l h => by
    rw [Submodule.mem_comap]; convert h using 1; ext; simp [act_apply, m0]) hu)
  obtain ⟨y, e⟩ := X.isLevel_std.tors.le (conn_tors h)
  refine ⟨y, e ▸ h, ?_⟩
  have e := congrFun e ((), ⟨σ, hσ⟩)
  have hb := congrFun hb ((), ⟨σ, hσ⟩)
  simp [emb, act_apply] at e hb
  rwa [show m * y () = u () + b () from σ.injective (by simp [e, hb, mul_add, m0]),
    Valuation.map_add_eq_of_lt_left _ ((w.valuation_le_one _).trans_lt v)]

def ann (M : Submodule ℤ (n × X.Φ → ℂ)) (h : ∀ a : 𝓞 k, ∀ l ∈ M, act X a l ∈ M) (x : n → k) : Ideal (𝓞 k) where
  carrier := {a | emb X.Φ ((a : k) • x) ∈ M}
  zero_mem' := by simp
  add_mem' a b := by simpa [add_smul] using M.add_mem a b
  smul_mem' a b m := by simpa only [mem_setOf_eq, act_emb, smul_eq_mul, map_mul, mul_smul] using h a _ m

theorem conn_iff [Gd X.ι L] (hL : X.IsLevel L) {x : n → k} : emb X.Φ x ∈ conn X.ι L ↔ X.IsConn L x := by
  obtain ⟨m, m0, hm⟩ : ∃ m : 𝓞 k, m ≠ 0 ∧ emb X.Φ ((m : k) • x) ∈ L := by
    obtain ⟨m, a, b⟩ := hL.tors.ge ⟨x, rfl⟩
    exact ⟨m, by simpa, by rwa [← map_nsmul, ← Nat.cast_smul_eq_nsmul k] at b⟩
  have st (a : 𝓞 k) l (h : l ∈ conn X.ι L) := conn_map _ (act_mem X hL a) h
  refine ⟨fun h w hw => ?_, fun h => ?_⟩
  · obtain ⟨a, aw, u⟩ : ∃ a ∈ w.asIdeal, ∀ σ : X.Φ, ‖X.ι (σ.1 a)‖ = 1 := by
      choose v hv _ using fun σ : X.Φ => existsUnique_induces X.ι σ.1
      by_contra! N
      obtain ⟨o, -⟩ := N 0 (zero_mem _)
      obtain ⟨σ, -, le⟩ := (Ideal.subset_union_prime (s := .univ) (I := w.asIdeal) o o fun σ _ _ _ => (v σ).isPrime).1
        fun a ha => (N a ha).elim fun σ n => mem_iUnion₂.2 ⟨σ, by simp, (hv σ a).2 ((norm_int X _ a).lt_of_ne n)⟩
      exact hw ⟨σ, σ.2, HeightOneSpectrum.ext (w.isMaximal.eq_of_le (v σ).isPrime.ne_top le) ▸ hv σ⟩
    let I := ann X L (act_mem X hL) x
    have : Finite (𝓞 k ⧸ I) := I.finiteQuotientOfFreeOfNeBot ((Submodule.ne_bot_iff I).2 ⟨m, hm, m0⟩)
    obtain ⟨F, aF, F0, z⟩ := exists_fitting (ι := X.ι) _ (act_mem X hL a)
    obtain ⟨b, e⟩ := ((Finite.surjective_of_injective <| (injective_iff_map_eq_zero (AddMonoidHom.mulLeft (Ideal.Quotient.mk I a))).2 <|
      Ideal.Quotient.mk_surjective.forall.2 fun b e => Ideal.Quotient.eq_zero_iff_mem.2 <| of_not_not fun N => by
        have := aF.close (st b _ h)
        rw [zero_add, act_emb, z _ (by rw [act_emb, ← mul_smul]; exact (Ideal.Quotient.eq_zero_iff_mem (a := a * b)).1 e) N] at this
        simp [F0, det_act, u] at this).comp Ideal.Quotient.mk_surjective) 1
    exact ⟨a * b - 1, fun k => w.isPrime.one_notMem ((w.asIdeal.sub_mem_iff_right (Ideal.mul_mem_right _ _ aw)).1 k), (Ideal.Quotient.eq (I := I)).1 e⟩
  by_contra N
  obtain ⟨P, max, le⟩ := (ann X _ st x).exists_le_maximal ((Ideal.ne_top_iff_one _).2 (by simpa [ann] using N))
  let w : Pl k := ⟨P, max.isPrime, (Submodule.ne_bot_iff P).2 ⟨m, le (le_conn hm), m0⟩⟩
  obtain ⟨u, hu, v⟩ := unbounded X (w := w) (of_not_not fun n => (h w n).elim fun a k => k.1 (le (le_conn k.2))) m0
  have u0 : m * u () ≠ 0 := fun e => by simp [e] at v
  obtain ⟨b, d, e⟩ := w.exists_primeCompl_mul_eq_of_integer (m * u ())⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ v.le)
  let A : (Unit × X.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ := .pi fun a => a.2.1 (m * x a.1) • .proj ((), a.2)
  have hA y : A (emb X.Φ y) = emb X.Φ (y () • (m : k) • x) := by ext; simp [A, emb, -algebraMap_smul]; ring
  have := st b _ (conn_map A (by rintro _ ⟨y, rfl⟩; exact (congrArg (· ∈ L) (hA fun i => y i)).mpr (hL.smul _ _ hm)) hu)
  refine d.2 (le (show emb X.Φ (algebraMap (𝓞 k) k d • x) ∈ conn X.ι L from ?_))
  rwa [(inv_mul_eq_iff_eq_mul₀ u0).1 e, mul_comm, mul_comm _ (u ()), mul_smul, mul_smul, ← act_emb, ← hA]

theorem exists_idem (σ : k →+* ℂ) : ∃ c : _ → complexPadicIntegers X.ι, ∀ τ : k →+* ℂ, ∑ j, c j * τ (RingOfIntegers.basis k j) = if σ = τ then 1 else 0 := by
  let e := equivReindex k
  let M : Matrix (k →+* ℂ) (k →+* ℂ) (complexPadicIntegers X.ι) := of fun j τ => ⟨_, norm_int X τ (RingOfIntegers.basis k (e j))⟩
  have d : M.det.1 ^ 2 = discr k := by
    rw [discr_eq_basisMatrix_det_sq, ← (complexPadicIntegers X.ι).subtype_apply, RingHom.map_det]; congr 2; ext; simp [M, e]
  have u : ‖X.ι M.det.1‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, ← map_pow, d, map_intCast, ← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact eq_of_le_of_not_lt (Padic.norm_int_le_one _) (Padic.norm_intCast_lt_one_iff.not.2 X.unr)
  obtain ⟨N, h⟩ := (M.isUnit_iff_isUnit_det.2 (.of_mul_eq_one ⟨M.det.1⁻¹, show ‖X.ι M.det.1⁻¹‖ ≤ 1 by simp [u]⟩ (Subtype.ext (mul_inv_cancel₀ (ne_of_norm u))))).exists_left_inv
  refine ⟨fun j => N σ (e.symm j), fun τ => ?_⟩
  rw [← e.sum_comp]
  simpa [mul_apply, one_apply, apply_ite Subtype.val, M] using congrArg (fun A => (A σ τ).1) h

theorem exists_eigen (σ : X.Φ) : ∃ t ω, At X.ι (stdLat X.Φ Unit) 0 t ∧ t 0 = 0 ∧ ω ≠ 0 ∧ dd t = Pi.single ((), σ) ω ∧
    ∀ G, At X.ι (stdLat X.Φ Unit) 0 G → ‖X.ι (dd G ((), σ))‖ ≤ ‖X.ι ω‖ := by
  have T := par X.ι (stdLat X.Φ Unit)
  have : Nonempty X.Φ := ⟨σ⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => ‖X.ι (dd (T.t b) ((), σ))‖
  obtain ⟨c, hc⟩ := exists_idem X σ
  have a j := (T.reg b).pull _ (act_mem X X.isLevel_std (RingOfIntegers.basis k j))
  refine ⟨_, dd (T.t b) ((), σ), at_sum (s := .univ) zero_tors fun j _ => (a j).smul (c j).2, by simp [T.zero],
    fun e => T.ne (det_eq_zero_of_column_eq_zero ((), σ) fun i => by simpa [e] using hb i), ?_, fun G aG => ?_⟩
  · rw [differentialAtZero_sum fun j => (a j).smul (c j).2]
    ext ⟨⟨⟩, τ⟩
    by_cases h : σ = τ <;> simp [differentialAtZero_const_mul (a _), differentialAtZero_comp_linearMap (T.reg b), dotProduct, act_apply, Pi.single_apply, mul_left_comm (c _).1, ← Finset.mul_sum, hc, h]
  · obtain ⟨g, hg, e⟩ := T.span aG
    rw [differential_eq_vecMul_of_sum hg T.reg T.zero e]
    exact sum_le (norm_nonneg _) fun i _ => (mul_le (hg i).le).trans (hb i)

def prj (i : n) : (n × X.Φ → ℂ) →ₗ[ℂ] Unit × X.Φ → ℂ := .funLeft ℂ ℂ fun a => (i, a.2)
def inc (i : n) : (Unit × X.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ := .pi fun a => (if a.1 = i then 1 else 0 : ℂ) • .proj ((), a.2)
theorem inc_apply (i : n) (z a) : inc X i z a = if a.1 = i then z ((), a.2) else 0 := boole_mul _ _
theorem prj_mem (i : n) : ∀ l ∈ stdLat X.Φ n, prj X i l ∈ stdLat X.Φ Unit := by rintro _ ⟨y, rfl⟩; exact ⟨fun _ => y i, rfl⟩
theorem inc_mem (i : n) : ∀ l ∈ stdLat X.Φ Unit, inc X i l ∈ stdLat X.Φ n := by
  rintro _ ⟨y, rfl⟩; exact ⟨Pi.single i (y ()), funext fun a => by by_cases h : a.1 = i <;> simp [inc_apply, emb, h]⟩
theorem sum_inc (z : n × X.Φ → ℂ) : ∑ i, inc X i (prj X i z) = z := by ext; simp [inc_apply, prj]

theorem exists_square (hL : X.IsLevel L) : ∃ (L₁ : _) (E : ((Bool × n) × X.Φ → ℂ) ≃ₗ[ℂ] (n × X.Φ → ℂ) × (n × X.Φ → ℂ)),
    Gd X.ι L₁ ∧ ∀ z, z ∈ L₁ ↔ (E z).1 ∈ L ∧ (E z).2 ∈ L := by
  let P (e : Bool) : ((Bool × n) × X.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ := .funLeft ℂ ℂ fun a => ((e, a.1), a.2)
  obtain ⟨L₁, h⟩ : ∃ L₁ : Submodule ℤ ((Bool × n) × X.Φ → ℂ), ∀ z, z ∈ L₁ ↔ ∀ e, P e z ∈ L := ⟨⨅ e, L.comap ((P e).restrictScalars ℤ), by simp⟩
  obtain ⟨m, m0, a⟩ := hL.lat.exists_nsmul (hL.tors.trans X.isLevel_std.tors.symm)
  obtain ⟨m', m0', b⟩ := X.isLevel_std.lat.exists_nsmul (X.isLevel_std.tors.trans hL.tors.symm)
  have a z (hz : z ∈ L₁) : m • z ∈ stdLat X.Φ _ := by
    choose y e using fun e => AddMonoidHom.mem_range.1 (a _ ((h z).1 hz e))
    exact ⟨fun i => y i.1 i.2, funext fun i => congrFun (e i.1.1) (i.1.2, i.2)⟩
  have b : ∀ z ∈ stdLat X.Φ _, m' • z ∈ L₁ := by rintro _ ⟨y, rfl⟩; exact (h _).2 fun e => b _ ⟨fun i => y (e, i), rfl⟩
  refine ⟨L₁, ⟨(P false).prod (P true), fun z a => cond a.1.1 z.2 z.1 (a.1.2, a.2), fun z => by ext ⟨⟨_ | _, _⟩, _⟩ <;> rfl, fun _ => rfl⟩,
    gd X (X.isLevel_std.lat.of_nsmul m0 a fun z hz => ⟨m', m0', b z hz⟩) (.trans (Subset.antisymm ?_ ?_) X.isLevel_std.tors), fun z => (h z).trans Bool.forall_bool⟩
  · exact fun z ⟨r, r0, k⟩ => ⟨m * r, mul_ne_zero m0 r0, mul_smul m r z ▸ a _ k⟩
  · exact fun z ⟨r, r0, k⟩ => ⟨m' * r, mul_ne_zero m0' r0, mul_smul m' r z ▸ b _ k⟩

end ArtinSoluble.Z.K.ResidueDiscFormalGroup
