import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.StandardLevel
noncomputable section
open Matrix NumberField Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.WittRigidity
open Good
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {f f' g g' : (n × X.Φ → ℂ) → ℂ} {q : Tor k n} {a : 𝓞 k} {m : ℕ} {σ : RingAut ℂ}
  {τ : Tor k n →ₗ[𝓞 k] Tor k n} {c : ℂ}
local notation "𝐋" => stdLat (CMTypeData.Φ X) n

theorem norm_ι (c : ℂ) : ‖X.ι c‖ = ‖X.j c‖ := norm_algebraMap' ℂ_[p] (X.j c)

variable (X) in
theorem exists_per' {x : ℂ_[p]} (h : ‖x‖ ≤ 1) : ∃ t : ℂ, Per p t ∧ ‖x - X.ι t‖ < 1 :=
  let ⟨_, a, b⟩ := exists_per h; ⟨_, a.map X.j.symm.toRingHom, by simpa [CMTypeData.ι] using b⟩

theorem inert_per (h : Inert X.j σ) (hc : Per p c) : σ c = c := by
  obtain rfl | ⟨m, hm, e⟩ := hc.cases
  exacts [map_zero _, h.root hm e]

theorem inert_norm (h : Inert X.j σ) : ‖X.ι (σ c)‖ = ‖X.ι c‖ := by rw [norm_ι, norm_ι, h.norm]

theorem inert_near (h : Inert X.j σ) (hc : ‖X.ι c‖ ≤ 1) : ‖X.ι (σ c - c)‖ < 1 := by
  obtain ⟨t, ht, l⟩ := exists_per' X hc
  rw [← map_sub] at l
  simpa [inert_per h ht] using padicComplex_norm_add_lt ((inert_norm h).trans_lt l) ((norm_neg _).trans_lt l)

theorem inert_unr (j : ℂ ≃+* PadicAlgCl p) (s : Finset (PadicAlgCl p)) : ∀ᶠ σ in Fix, Inert j σ → ∀ c ∈ unr j s, σ c = c := by
  filter_upwards [s.eventually_all.2 fun x _ => fix (j.symm x)] with σ hs h c hc
  rw [← j.symm_apply_apply c]
  refine (Subfield.closure_le (t := (σ.toRingHom.comp j.symm.toRingHom).eqLocusField j.symm.toRingHom)).2 ?_ hc
  rintro x (⟨r, rfl⟩ | hx | ⟨m, hm, e⟩)
  · have c := (AddMonoidHomClass.isometry_of_norm ((j.symm.trans σ).trans j) fun x => by simp [h.norm]).continuous
    have := (Padic.denseRange_ratCast p).equalizer (c.comp (continuous_algebraMap ℚ_[p] _)) (continuous_algebraMap _ _) (by ext; simp)
    exact j.eq_symm_apply.2 (congrFun this r)
  · exact hs x hx
  · exact h.root (z := j.symm x) hm (by rw [← map_pow, e, map_one])

theorem exists_tau {act} (A : IsAct 𝐋 act) (c : TorsionAffineCoordinates 𝐋) :
    ∀ᶠ σ in Fix, ∃ τ : Tor k n →ₗ[𝓞 k] Tor k n, Function.Injective τ ∧ ∀ z q, Rep X z q → Rep X (act σ z) (τ q) := by
  classical
  let D (a : 𝓞 k) : Matrix (n × X.Φ) (n × X.Φ) ℂ := diagonal fun i => i.2.1 a
  have sm (a) {z q} (h : Rep X z q) : Rep X (D a *ᵥ z) (a • q) := by
    obtain ⟨y, rfl, rfl⟩ := h
    exact ⟨a • y, funext fun i => by rw [mulVec_diagonal]; exact map_mul i.2.1 (a : k) _, map_smul _ _ _⟩
  have b := RingOfIntegers.basis k
  filter_upwards [c.acts A, eventually_all.2 fun i => A.mulVec c (D (b i)) fun l hl =>
    rep_zero.1 (by simpa using sm (b i) (rep_zero.2 hl))] with σ B hb
  choose τ hτ using fun q => exists_rep (B.mem (rep_pt X q).tor)
  have key {z q} (h : Rep X z q) : Rep X (act σ z) (τ q) :=
    (hτ q).iff.2 (mk_eq.1 (B.congr h.tor (mk_eq.2 ((rep_pt X q).iff.1 h))))
  let τ' : Tor k n →+ Tor k n := .mk' τ fun q r => (key ((rep_pt X q).add (rep_pt X r))).unique
    (((hτ q).add (hτ r)).iff.2 (mk_eq.1 (B.add _ (rep_pt X q).tor _ (rep_pt X r).tor)))
  have lin (i q) : τ' (b i • q) = b i • τ' q := ((key (sm _ (rep_pt X q))).iff.2 (hb i _ (rep_pt X q).tor)).unique (sm _ (hτ q))
  refine ⟨⟨τ'.toAddHom, fun a q => show τ' (a • q) = a • τ' q from ?_⟩, fun q r (e : τ q = τ r) => ?_, fun _ _ => key⟩
  · rw [← b.sum_repr a]; simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, lin]
  refine (rep_pt X q).unique ((rep_pt X r).iff.2 (mk_eq.1 ((c.g_eq (rep_pt X q).tor).1 fun i => σ.injective ?_)))
  rw [B.val i _ (rep_pt X q).tor, B.val i _ (rep_pt X r).tor]
  exact (c.g_eq (hτ q).tor).2 (mk_eq.2 ((hτ r).iff.1 (e ▸ hτ q))) i

variable (H σ τ) in
structure Acts : Prop where
  pol : IsPol 𝐋 H
  inert : Inert X.j σ
  inj : Function.Injective τ
  conj : ∀ m : ℕ, ∀ f ∈ N 𝐋 (m • H), ∃ f' ∈ N 𝐋 (m • H), ∀ x ∈ two 𝐋, f' x = σ (f x)
  val : ∀ (m : ℕ) q, ∃ c ≠ 0, ∀ f ∈ N 𝐋 (m • H), ∀ f' ∈ N 𝐋 (m • H), (∀ x ∈ two 𝐋, f' x = σ (f x)) →
    σ (f (pt X q)) = c * f' (pt X (τ q))

theorem exists_acts (h : IsPol 𝐋 H) : ∀ᶠ σ in Fix, Inert X.j σ → ∃ τ, Acts H σ τ := by
  obtain ⟨c⟩ := nonempty_co h
  obtain ⟨act, A⟩ := exists_act c
  obtain ⟨d, hd, ne⟩ := N_generic h
  obtain ⟨s, hs⟩ := (inert_values X.j X.odd (hyp X n).cm h hd).exists
  let E (σ : RingAut ℂ) (m : ℕ) (f f' : (n × X.Φ → ℂ) → ℂ) :=
    f' ∈ N 𝐋 (m • H) ∧ ∀ z ∈ tor 𝐋, σ (f z / (d ^ m) z) = f' (act σ z) / (d ^ m) (act σ z)
  have base {m : ℕ} (hm : m ≠ 0) : ∀ᶠ σ in Fix, ∀ f ∈ N 𝐋 (m • H), ∃ f', E σ m f f' := by
    obtain ⟨r, x, b, -, hb, e⟩ := N_basis (h.nsmul hm)
    filter_upwards [eventually_all.2 fun i => A (h.nsmul hm) (hb i) (N_pow hd m) fun z hz => pow_ne_zero m (ne z hz)] with σ k f hf
    refine ⟨∑ i, σ (f (x i)) • b i, sum_mem fun i _ => Submodule.smul_mem _ _ (hb i), fun z hz => ?_⟩
    rw [e f hf z]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, map_sum, map_mul, k _ z hz]
  filter_upwards [base one_ne_zero, base four_ne_zero, exists_tau A c, inert_unr X.j s,
    inert_points X.j X.odd (hyp X n).cm c A] with σ b1 b4 ⟨τ, inj, hτ⟩ un pts I
  have fd (x hx) := un I _ (hs x hx)
  have cj {m f f'} (e : E σ m f f') (hm : m ≠ 0) (x) (hx : x ∈ two 𝐋) : f' x = σ (f x) := by
    have := (e.2 x (two_le hx)).trans (N_ratio (h.nsmul hm) e.1 (N_pow hd m) (pts I x hx))
    rwa [map_div₀, Pi.pow_apply, map_pow, fd x hx, div_left_inj' (pow_ne_zero _ (ne x (two_le hx))), eq_comm] at this
  have pw (e : ℕ) : ∀ f ∈ N 𝐋 ((4 * 2 ^ e) • H), ∃ f', E σ (4 * 2 ^ e) f f' := by
    induction e with
    | zero => exact b4
    | succ e ih =>
      have := (h.nsmul (pow_ne_zero e two_ne_zero)).mul_eq
      rw [smul_smul, smul_smul, show 8 * 2 ^ e = 4 * 2 ^ e + 4 * 2 ^ e by ring] at this
      rw [show 4 * 2 ^ (e + 1) = 4 * 2 ^ e + 4 * 2 ^ e by ring]
      generalize 4 * 2 ^ e = m at *
      rintro _ ⟨θ, hθ, rfl⟩
      refine Submodule.mul_induction_on (this.ge hθ) (fun a ha b hb => ?_) fun a b ⟨f, f1, f2⟩ ⟨g, g1, g2⟩ =>
        ⟨f + g, add_mem f1 g1, fun z hz => by simp only [map_add, Pi.add_apply, add_div, f2 z hz, g2 z hz]⟩
      obtain ⟨f, f1, f2⟩ := ih _ ⟨a, ha, rfl⟩
      obtain ⟨g, g1, g2⟩ := ih _ ⟨b, hb, rfl⟩
      refine ⟨f * g, by rw [add_smul]; exact N_mul f1 g1, fun z hz => ?_⟩
      simp only [add_smul, normalisedValueMap_apply, normalisedValue_mul, pow_add, Pi.mul_apply, ← div_mul_div_comm, map_mul, ← f2 z hz, ← g2 z hz]
  have big (m : ℕ) : ∃ j : ℕ, m + j ≠ 0 ∧ ∀ f ∈ N 𝐋 (m • H + j • H), ∃ f', E σ (m + j) f f' := by
    have := m.lt_two_pow_self
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ 4 * 2 ^ m)
    exact ⟨j, by omega, by rw [← add_smul, ← e]; exact pw m⟩
  refine ⟨τ, h, I, inj, fun m f hf => ?_, fun m q => ?_⟩ <;> obtain ⟨j, j0, hj⟩ := big m
  · refine N_div (H' := j • H) (by rw [← add_smul, ← add_smul]; exact h.nsmul (by omega)) fun z => ?_
    obtain ⟨ψ, hψ, nz, fx⟩ : ∃ ψ ∈ N 𝐋 H, ψ z ≠ 0 ∧ ∀ x ∈ two 𝐋, σ (ψ x) = ψ x := by
      obtain ⟨B⟩ := nonempty_bas h
      obtain ⟨g, hg, nz⟩ := N_ne h z
      rw [B.eq g hg] at nz
      obtain ⟨i, -, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
      exact ⟨_, (B.mem i).1, right_ne_zero_of_mul nz, B.fix (fun f hf => (b1 f (by simpa)).imp fun f' e =>
        ⟨by simpa using e.1, cj e one_ne_zero⟩) i⟩
    obtain ⟨G, e⟩ := hj _ (N_mul hf (N_pow hψ j))
    exact ⟨_, N_pow hψ j, pow_ne_zero j nz, G, by rw [← add_smul]; exact e.1, fun x hx => by simp [cj e j0 x hx, fx x hx]⟩
  have n1 := (map_ne_zero σ).2 (ne _ (rep_pt X q).tor)
  have n2 := ne _ (rep_pt X (τ q)).tor
  refine ⟨_, div_ne_zero (pow_ne_zero m n1) (pow_ne_zero m n2), fun f hf f' hf' k => ?_⟩
  obtain ⟨G, e⟩ := hj _ (N_mul hf (N_pow hd j))
  obtain rfl : G = f' * d ^ j := N_ext (h.nsmul j0) e.1 (by rw [add_smul]; exact N_mul hf' (N_pow hd j)) fun x hx => by
    simp [cj e j0 x hx, fd x hx, k x hx]
  have := (e.2 _ (rep_pt X q).tor).trans ((hτ _ _ (rep_pt X q)).ratio (h.nsmul j0) e.1 (N_pow hd _))
  simp only [rat, Pi.mul_apply, Pi.pow_apply, map_div₀, map_mul, map_pow, pow_add] at this
  field_simp at this ⊢
  linear_combination this

namespace Acts
variable (A : Acts H σ τ)
include A

theorem rat_eq (hf : f ∈ N 𝐋 (m • H)) (hf' : f' ∈ N 𝐋 (m • H)) (hg : g ∈ N 𝐋 (m • H)) (hg' : g' ∈ N 𝐋 (m • H))
    (ef : ∀ x ∈ two 𝐋, f' x = σ (f x)) (eg : ∀ x ∈ two 𝐋, g' x = σ (g x)) (q) : σ (rat f g q) = rat f' g' (τ q) := by
  obtain ⟨c, c0, h⟩ := A.val m q
  rw [rat, map_div₀, h f hf f' hf' ef, h g hg g' hg' eg, mul_div_mul_left _ _ c0, rat]

theorem sub_mem (q) : q - τ q ∈ Off n X.connᶜ := by
  by_contra nc
  obtain ⟨c, h1, -, h2⟩ := X.exists_chart X.isLevel_std {rep q} {rep (τ q)} ∅ (by simpa [isConn_iff]) (by simp)
  obtain ⟨m, o⟩ := Model.Params.exists_pol A.pol c.pol
  obtain ⟨g, hg, g1⟩ := exists_eq_one (hyp X n) (o.add A.pol) (rep_pt X q).tor
  obtain ⟨f, hf, f1, f0⟩ : ∃ f ∈ IntegralNormalisedThetaSet 𝐋 ((2 * m + 2) • H) X.ι, IsUnitAtTorsionPoint f q ∧ f (pt X (τ q)) = 0 := by
    refine ⟨g * normalisedValue c.H c.θ ^ 2, ?_, ?_, ?_⟩
    · convert mul_mem_NI hg (pow_mem_NI (normalizedValue_mem_NI c.int) 2) using 2; module
    · simp [IsUnitAtTorsionPoint, g1, show ‖X.ι (normalisedValue c.H c.θ (pt X q))‖ = 1 from (h1 _ (Finset.mem_singleton_self _)).2]
    · simp [normalisedValue, show c.θ (pt X (τ q)) = 0 from not_not.1 (h2 _ (Finset.mem_singleton_self _))]
  obtain ⟨B⟩ := nonempty_bas (A.pol.nsmul (m := 2 * m + 2) (by omega))
  obtain ⟨c, -, h⟩ := A.val (2 * m + 2) q
  have h (i) := h _ (B.mem i).1 _ (B.mem i).1 fun x hx => (B.fix (A.conj _) i x hx).symm
  have : ‖X.ι (∑ i, f (B.x i) * (σ (B.b i (pt X q)) - B.b i (pt X q)))‖ < 1 := by
    rw [map_sum]
    refine Finset.sum_induction _ (‖·‖ < 1) (fun _ _ => padicComplex_norm_add_lt) (by simp) fun i _ => ?_
    rw [map_mul, mul_comm]
    exact (nmul le_rfl (hf.2 _ (two_le (B.two i)))).trans_lt (inert_near A.inert ((B.mem i).2 _ (rep_pt X q).tor))
  simp only [h, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum, ← B.eq f hf.1, f0] at this
  exact f1.not_lt (by simpa using this)

theorem etale (h : q ∈ Off n X.conn) : τ q = q :=
  (sub_eq_zero.1 (off_eq_zero (Submodule.sub_mem _ h (off_map τ h)) (A.sub_mem q))).symm

theorem mult (ha : IsMul X a) [Fintype (Ker X n a)] :
    ∃ e : Ker X n a ≃ Ker X n a, (∀ t, (e t).1 = τ t) ∧ ∀ (χ : AddChar (Ker X n a) ℂ) t, σ (χ t) = χ (e t) := by
  let r : Ker X n a →ₗ[𝓞 k] Ker X n a := τ.restrict fun t h =>
    ⟨off_map τ h.1, show a • τ t = 0 by rw [← map_smul, show a • t = 0 from h.2, map_zero]⟩
  have bij : Function.Bijective r := Finite.injective_iff_bijective.1 fun _ _ h => Subtype.ext (A.inj (congrArg Subtype.val h))
  refine ⟨.ofBijective r bij, fun _ => rfl, fun χ => ?_⟩
  obtain ⟨m, hm, f, hf, g, hg, uf, ug, e⟩ := exists_char A.pol χ 0
  simp only [zero_add] at e
  obtain ⟨f', hf', ef⟩ := A.conj m f hf.1
  obtain ⟨g', hg', eg⟩ := A.conj m g hg.1
  have o := A.pol.nsmul hm
  let η := σ.toMonoidHom.compAddChar χ / χ.compAddMonoidHom r.toAddMonoidHom
  by_cases h1 : η = 1
  · exact DFunLike.congr_fun (div_eq_one.1 h1)
  obtain ⟨x, hx, le⟩ := trace_max ha (o.add o) (Submodule.sub_mem _ (N_mul hf' hg.1) (N_mul hf.1 hg'))
    (mul_mem_NI hf ⟨hg', fun z hz => (hyp X n).dense o hg' (fun x hx => by rw [eg x hx, inert_norm A.inert]; exact hg.2 x (two_le hx)) hz⟩)
    (q := 0) (by rw [IsUnitAtTorsionPoint, Pi.mul_apply, map_mul, norm_mul, uf, eg _ (le_two (rep_zero.1 (rep_pt X 0))), inert_norm A.inert, ug, one_mul]) 1
  have key (t) : rat (f' * g - f * g') (f * g') (r t).1 = η t - 1 := by
    have e' : rat f' g' (r t).1 = σ (χ t) := by rw [← e]; exact (A.rat_eq hf.1 hf' hg.1 hg' ef eg t).symm
    obtain ⟨n1, n2⟩ := div_ne_zero_iff.1 ((e (r t)).trans_ne (χ.val_isUnit _).ne_zero)
    obtain ⟨n3, n4⟩ := div_ne_zero_iff.1 (e'.trans_ne ((χ.val_isUnit _).map σ).ne_zero)
    rw [show η t = σ (χ t) / χ (r t) from AddChar.div_apply' _ _ _, ← e', ← e]
    simp only [rat, Pi.sub_apply, Pi.mul_apply]; field_simp
  rw [← bij.sum_comp] at le
  simp only [zero_add, AddChar.one_apply, one_mul, key, Finset.sum_sub_distrib, AddChar.sum_eq_zero_of_ne_one h1] at le
  refine absurd (le.trans_lt (c := 1) ?_) (by simp)
  rw [show (f' * g - f * g') x = (σ (f x) - f x) * g x + (σ (g x) - g x) * -f x by simp [ef x hx, eg x hx]; ring, map_add, map_mul, map_mul]
  have lf := hf.2 x (two_le hx)
  have lg := hg.2 x (two_le hx)
  exact padicComplex_norm_add_lt ((nmul le_rfl lg).trans_lt (inert_near A.inert lf)) ((nmul le_rfl (by simpa)).trans_lt (inert_near A.inert lg))

end Acts

variable (H) in
structure IsDef (K : Subfield ℂ) (ϖ : ℂ_[p]) : Prop where
  small : Small ϖ
  fix : ∀ c, (∀ σ τ, Acts H σ τ → σ c = c) → c ∈ K
  disc : ∀ c ∈ K, ‖X.ι c‖ < 1 → ‖X.ι c‖ ≤ ‖ϖ‖
  per : ∀ c, Per p c → c ∈ K
  bas : ∀ (m : ℕ) (B : Bas (m • H)) i, ∀ x ∈ two 𝐋, B.b i x ∈ K
  sum : ∀ (m : ℕ), ∀ f ∈ N 𝐋 (m • H), ∀ g ∈ N 𝐋 (m • H), (∀ x ∈ two 𝐋, f x ∈ K) → (∀ x ∈ two 𝐋, g x ∈ K) → ∀ q ∈ Off n X.conn,
    ∀ a, IsMul X a → ∀ [Fintype (Ker X n a)] (χ : AddChar (Ker X n a) ℂ), ∑ t, χ t * rat f g (q + t) ∈ K

theorem exists_def (h : IsPol 𝐋 H) (hf : f ∈ N 𝐋 H) : ∃ K ϖ, IsDef H K ϖ ∧ ∀ x ∈ two 𝐋, f x ∈ K := by
  obtain ⟨s, hs⟩ := (inert_values X.j X.odd (hyp X n).cm h hf).exists
  obtain ⟨K, hK⟩ : ∃ K : Subfield ℂ, ∀ {c}, c ∈ K ↔ ∀ σ τ, Acts H σ τ → (∀ c ∈ unr X.j s, σ c = c) → σ c = c :=
    ⟨⨅ (σ) (τ) (_ : Acts H σ τ) (_ : ∀ c ∈ unr X.j s, σ c = c), σ.toRingHom.eqLocusField (.id _), by
      simp only [Subfield.mem_iInf]; exact Iff.rfl⟩
  obtain ⟨t, ht⟩ := (mem_unr X.j (S := (K : Set ℂ)) (f := id) (by
    filter_upwards [exists_acts h, inert_unr X.j s] with σ a b I c hc using (a I).elim fun τ A => hK.1 hc σ τ A (b I))).exists
  obtain ⟨w, -, w1, w2⟩ := discrete X.j t
  simp only [← norm_ι] at w1 w2
  obtain ⟨ϖ, sm, le⟩ : ∃ ϖ : ℂ_[p], Small ϖ ∧ ‖X.ι w‖ ≤ ‖ϖ‖ :=
    (le_total ‖X.ι w‖ ‖(p : ℂ_[p])‖).elim (⟨_, small_p p, ·⟩) (⟨_, ⟨·, w1⟩, le_rfl⟩)
  refine ⟨K, ϖ, ⟨sm, fun c h => hK.2 fun σ τ A _ => h σ τ A,
    fun c hc l => (w2 c (ht c hc) l).trans le, fun c hc => hK.2 fun _ _ A _ => inert_per A.inert hc,
    fun m B i x hx => hK.2 fun _ _ A _ => B.fix (A.conj m) i x hx, fun m f hf g hg kf kg q hq a ha _ χ => hK.2 fun σ τ A u => ?_⟩,
    fun x hx => hK.2 fun _ _ _ u => u _ (hs x hx)⟩
  obtain ⟨e, e1, e2⟩ := A.mult ha
  rw [map_sum]
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rw [map_mul, e2, e1, A.rat_eq hf hf hg hg (fun x hx => (hK.1 (kf x hx) σ τ A u).symm) fun x hx => (hK.1 (kg x hx) σ τ A u).symm,
    map_add, A.etale hq]

end ArtinSoluble.Z.K.WittRigidity
