import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeCount.Algebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YDeep1
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module TrivSqZeroExt Matrix

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {z : Point (Y n b S)} {J : Finset F.Prime} {w : F.Prime}

theorem charP_k (hp : (p : Y n b S) ∈ z.ker) : CharP z.k p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hp)

theorem t_eq_zero (h0 : I0 n b S ≤ z.ker) : z.f ∘ (upt n b S).t = 0 := (I0_le_iff.1 h0).2

theorem chi_eq (i : Fin (n + 1)) (g : F.G) : z.f (((upt n b S).x g).y i i) = z.pt.χ i g := rfl

def chiHom (h0 : I0 n b S ≤ z.ker) (i : Fin (n + 1)) : F.G →* z.k where
  toFun g := z.pt.χ i g
  map_one' := by simp [GPt.χ, z.isPt.one]
  map_mul' g g' := by
    simp only [GPt.χ, z.isPt.mul, groupMul_y_eq_algebraMul]
    rw [(I0_le_iff.1 h0).2, twistedMul_zero_apply_diag₂]

theorem chi_ne_zero (h0 : I0 n b S ≤ z.ker) (i : Fin (n + 1)) (g : F.G) : z.pt.χ i g ≠ 0 :=
  ((Group.isUnit g).map (chiHom h0 i)).ne_zero

theorem chi_pow (h0 : I0 n b S ≤ z.ker) (i : Fin (n + 1)) (g : F.G) (m : ℕ) :
    z.pt.χ i (g ^ m) = z.pt.χ i g ^ m :=
  map_pow (chiHom h0 i) g m

theorem delta_eq (hw : ¬ Wild w) (i : Fin (n + 1)) (g : F.G) : z.pt.δ w i g = z.pt.χ i g := by
  simp [GPt.δ, GPt.loc, GPt.χ, z.isPt.k_tame w hw]

theorem eps_eq_one (hd : Deep w) {g : F.G} (hg : g ∈ Dec w) : F.ε g = 1 :=
  hd.2 ⟨hg, g.2⟩

theorem rel_iff (hd : Deep w) (a : Fin (n + 1) → ℤ) :
    z.pt.Rel w a ↔ ∀ g ∈ Dec w, ∏ i, z.pt.χ i g ^ a i = 1 := by
  refine ⟨fun h g hg => ?_, fun h g hg _ => ?_⟩
  · simpa only [delta_eq hd.not_wild] using h g hg (eps_eq_one hd hg)
  · simpa only [delta_eq hd.not_wild] using h g hg

theorem exists_primitive (hp : (p : Y n b S) ∈ z.ker) (D : Set F.G) (N : ℕ) :
    ∀ a : Fin (n + 1) → ℤ, ∑ j, (a j).natAbs ≤ N → a ≠ 0 →
    (∀ g ∈ D, ∏ j, z.pt.χ j g ^ a j = 1) →
    ∃ (c : ℤ) (a' : Fin (n + 1) → ℤ), a = c • a' ∧ c ≠ 0 ∧ (∀ g ∈ D, ∏ j, z.pt.χ j g ^ a' j = 1) ∧
      ∃ j, (a' j : z.k) ≠ 0 := by
  have := charP_k hp
  induction N with
  | zero =>
    intro a h ne
    exact absurd (funext fun j => Int.natAbs_eq_zero.1 (Nat.le_zero.1
      ((Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h))) ne
  | succ N ih =>
    intro a h ne hD
    by_cases hall : ∃ j, (a j : z.k) ≠ 0
    · exact ⟨1, a, (one_smul _ _).symm, one_ne_zero, hD, hall⟩
    push Not at hall
    choose a₁ ha₁ using fun j => (CharP.intCast_eq_zero_iff z.k p _).1 (hall j)
    have ha : a = (p : ℤ) • a₁ := funext fun j => by simp [ha₁ j]
    have hne : a₁ ≠ 0 := fun e => ne (by rw [ha, e, smul_zero])
    have hD₁ : ∀ g ∈ D, ∏ j, z.pt.χ j g ^ a₁ j = 1 := by
      intro g hg
      apply frobenius_inj z.k p
      rw [map_one, frobenius_def, ← Finset.prod_pow, ← hD g hg]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ha₁ j, mul_comm (p : ℤ), _root_.zpow_mul, zpow_natCast]
    have hlt : ∑ j, (a₁ j).natAbs < ∑ j, (a j).natAbs := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      have h2 := (Fact.out : p.Prime).two_le
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · rw [ha₁ i, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · rw [ha₁ j, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_left (Int.natAbs_pos.2 hj) (by omega)
    obtain ⟨c, a', e, hc, h'⟩ := ih a₁ (by omega) hne hD₁
    exact ⟨p * c, a', by rw [ha, e, smul_smul], mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hc, h'⟩

theorem deg_pow_injective (hp : (p : Y n b S) ∈ z.ker) : Function.Injective fun x : z.k => x ^ b.deg w := by
  have := charP_k hp
  unfold Frame.deg
  split_ifs
  · exact frobenius_inj z.k p
  · simp [Function.Injective]

theorem exists_move (ok : Ok n b S) (h : IsFree J z) (h0 : I0 n b S ≤ z.ker) (hd : ∀ v, Wild v → z.pt.Distinct v)
    (X : F.Prime → Mat n z.k) (η : F.Prime → Fin (n + 1) → z.k) :
    ∃ d ∈ Der z.f (ts n b S), ∀ w ∈ J, ¬ Wild w → d ∘ (upt n b S).η w = η w ∧
      (∀ i, d (((upt n b S).x (frob w)).y i i) = X w i i) ∧
      ∃ m, ((upt n b S).x (frob w)).y.map d = X w + algebraCommutator 0 m (z.pt.x (frob w)).y := by
  obtain ⟨d, hd', -, H⟩ := h.exists_der ok hd (fun v _ => 0)
    (fun v _ => ⟨fun _ => zero_mem _, fun _ _ => by simp, fun _ _ => IsCont.const 0, fun _ _ _ => rfl⟩) X η
  refine ⟨d, hd', fun w hw hnw => ?_⟩
  obtain ⟨h1, m, h2⟩ := H w hw hnw
  rw [(I0_le_iff.1 h0).2] at h2
  exact ⟨h1, fun i => by
    have := congrFun (congrFun h2 i) i
    simpa [twistedBracket_zero_diag] using this, m, h2⟩

theorem der_t {d : Y n b S → z.k} (hd : d ∈ Der z.f (ts n b S)) (h0 : I0 n b S ≤ z.ker) :
    dual hd ∘ (upt n b S).t = 0 := by
  funext j
  have h1 : z.f ((upt n b S).t j) = 0 := congrFun (t_eq_zero h0) j
  have h2 : d ((upt n b S).t j) = 0 := hd.2.2 _ ⟨j, rfl⟩
  ext <;> simp [h1, h2]

def dualChi {d : Y n b S → z.k} (hd : d ∈ Der z.f (ts n b S)) (h0 : I0 n b S ≤ z.ker) (i : Fin (n + 1)) :
    F.G →* DualNumber z.k where
  toFun g := dual hd (((upt n b S).x g).y i i)
  map_one' := by simp [(isLocPt_universalPoint n b S).one]
  map_mul' g g' := by
    have := congrFun (congrFun (map_orderMul (upt n b S).t (dual hd) ((upt n b S).x g).y ((upt n b S).x g').y) i) i
    rw [der_t hd h0, twistedMul_zero_apply_diag₂] at this
    simpa [(isLocPt_universalPoint n b S).mul] using this

theorem der_tau {d : Y n b S → z.k} (hd : d ∈ Der z.f (ts n b S)) (h0 : I0 n b S ≤ z.ker) (hw : Deep w)
    (i : Fin (n + 1)) (hX : d (((upt n b S).x (frob w)).y i i) = 0) :
    d (((upt n b S).x (tau w)).y i i) =
      ∑ c : Fin (n + 1), d ((upt n b S).η w c) * (z.pt.χ i (frob w) ^ b.deg w - 1) ^ c.1 := by
  have h0' := congrArg (fun A : Mat n (Y n b S) => A.map (dual hd)) ((isLocPt_universalPoint n b S).chart w hw)
  beta_reduce at h0'
  rw [Matrix.map_add _ (map_add (dual hd)), Matrix.map_one _ (map_zero (dual hd)) (map_one (dual hd)),
    map_orderPolyShift, der_t hd h0] at h0'
  have h1 := congrFun (congrFun h0' i) i
  simp only [Matrix.add_apply, orderPolyShift_zero_diag, Matrix.one_apply_eq, Function.comp_apply, Matrix.map_apply] at h1
  have h2 : dual hd (((upt n b S).x (frob w ^ b.deg w)).y i i) = inl (z.pt.χ i (frob w) ^ b.deg w) := by
    show dualChi hd h0 i (frob w ^ b.deg w) = _
    have e : dualChi hd h0 i (frob w) = inl (z.pt.χ i (frob w)) := by
      ext <;> simp [dualChi, hX, chi_eq]
    rw [map_pow, e, inl_pow]
  simp only [h2, ← inl_one, ← inl_pow] at h1
  have h3 := congrArg snd h1
  simpa [snd_sum, mul_comm] using h3

theorem frob_cond (h0 : I0 n b S ≤ z.ker) (a : Fin (n + 1) → ℤ) (g : F.G)
    (ha : ∏ i, z.pt.χ i g ^ a i = 1) :
    ∃ e ∈ z.ker, ∃ P : z.k, P ≠ 0 ∧ ∀ d ∈ Der z.f (ts n b S),
      d e = P * ∑ i, (a i : z.k) * (d (((upt n b S).x g).y i i) / z.pt.χ i g) := by
  obtain ⟨e, he, P, hP, H⟩ :=
    exists_relation_element z.f (fun i => ((upt n b S).x g).y i i) (fun i => chi_ne_zero h0 i g) a ha
  exact ⟨e, he, P, hP, fun d hd => H _ d hd⟩

theorem deep (ok : Ok n b S) (h : IsFree J z) (h0 : I0 n b S ≤ z.ker) (hz : expectedDimension n S ≤ z.dim + 1) :
    (∀ w ∈ J, z.pt.Indep w) ∨
    z.dim + 1 = expectedDimension n S ∧ ∃ v ∈ J, Deep v ∧ (∀ w ∈ J, w ≠ v → z.pt.Indep w) ∧
      ∃ i l, i < l ∧ z.pt.OnlyRel v i l ∧ z.pt.Jordan v i := by
  classical
  have hp : (p : Y n b S) ∈ z.ker := h.p_mem
  have := charP_k hp
  have hf : IsFree ∅ z := h.anti ok.deep (Finset.empty_subset J)
  have hgen := fun v hv => hf.general ok (v := v) (by omega) hv
  have hdist : ∀ v, Wild v → z.pt.Distinct v := fun v hv => (hgen v hv).2.1
  have hW : finrank z.k (Der z.f (ts n b S)) ≤ expectedDimension n S := hf.tangentDim_le ok hdist
  have hU : finrank z.k (Der z.f (z.ker : Set (Y n b S))) = z.dim := Point.tangentDim_ker hp
  have hts : ts n b S ⊆ (z.ker : Set (Y n b S)) := fun x hx => h0 (Ideal.subset_span (Or.inr hx))
  have hle : Der z.f (z.ker : Set (Y n b S)) ≤ Der z.f (ts n b S) :=
    fun d hd => ⟨hd.1, hd.2.1, fun a ha => hd.2.2 a (hts ha)⟩
  have hfin := finite_Der (p := p) hp (ts n b S)
  have key : ∀ e₁ ∈ z.ker, ∀ e₂ ∈ z.ker, ∀ d₁ ∈ Der z.f (ts n b S), ∀ d₂ ∈ Der z.f (ts n b S),
      d₁ e₁ * d₂ e₂ = d₁ e₂ * d₂ e₁ := fun e₁ h₁ e₂ h₂ d₁ m₁ d₂ m₂ =>
    eq_of_ne_zero_codim hle (by omega) (fun d hd => hd.2.2 e₁ h₁) (fun d hd => hd.2.2 e₂ h₂) m₁ m₂
  have hmove := exists_move ok h h0 hdist
  have hdeep : ∀ w ∈ J, ¬ z.pt.Indep w → Deep w := fun w hw hn =>
    (ok.deep _ (S.mem_primes.1 (h.subset hw))).resolve_left fun hw' => hn (hgen w hw').1
  have hfrob : ∀ w, Deep w → ∀ a, z.pt.Rel w a → ∏ i, z.pt.χ i (frob w) ^ a i = 1 := fun w hd a ha =>
    (rel_iff hd a).1 ha _ (frob_mem w)
  let X1 : F.Prime → Fin (n + 1) → F.Prime → Mat n z.k := fun w j v =>
    if v = w then Matrix.diagonal (Pi.single j 1) else 0
  have hone : ∀ w ∈ J, ∀ j, Deep w → ∃ d ∈ Der z.f (ts n b S),
      (∀ i, d (((upt n b S).x (frob w)).y i i) = if i = j then 1 else 0) ∧
      ∀ v ∈ J, Deep v → v ≠ w → ∀ i, d (((upt n b S).x (frob v)).y i i) = 0 := by
    intro w hw j hd
    obtain ⟨d, hd', H⟩ := hmove (X1 w j) 0
    refine ⟨d, hd', fun i => ?_, fun v hv hvd ne i => ?_⟩
    · rw [(H w hw hd.not_wild).2.1 i]; simp [X1, Pi.single_apply]
    · rw [(H v hv hvd.not_wild).2.1 i]; simp [X1, ne]
  have hcond : ∀ w ∈ J, ¬ z.pt.Indep w → ∃ (a : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (P : z.k) (e : Y n b S),
      z.pt.Rel w a ∧ (a j : z.k) ≠ 0 ∧ P ≠ 0 ∧ e ∈ z.ker ∧ ∀ d ∈ Der z.f (ts n b S),
        d e = P * ∑ i, (a i : z.k) * (d (((upt n b S).x (frob w)).y i i) / z.pt.χ i (frob w)) := by
    intro w hw hn
    have hd := hdeep w hw hn
    obtain ⟨a₀, ha₀, hne⟩ : ∃ a, z.pt.Rel w a ∧ a ≠ 0 := by
      simpa [GPt.Indep] using hn
    obtain ⟨c, a, -, -, ha, j, hj⟩ := exists_primitive hp _ _ a₀ le_rfl hne ((rel_iff hd a₀).1 ha₀)
    obtain ⟨e, he, P, hP, H⟩ := frob_cond h0 a (frob w) (ha _ (frob_mem w))
    exact ⟨a, j, P, e, (rel_iff hd a).2 ha, hj, hP, he, H⟩
  by_cases hall : ∀ w ∈ J, z.pt.Indep w
  · exact Or.inl hall
  push Not at hall
  obtain ⟨w, hw, hn⟩ := hall
  have hd := hdeep w hw hn
  obtain ⟨a, j, P, e, ha, hj, hP, he, He⟩ := hcond w hw hn
  obtain ⟨d₁, hd₁, hd₁w, hd₁v⟩ := hone w hw j hd
  have hd₁e : d₁ e ≠ 0 := by
    rw [He d₁ hd₁, Finset.sum_eq_single j (fun i _ hi => by simp [hd₁w, hi]) (by simp), hd₁w, if_pos rfl]
    exact mul_ne_zero hP (mul_ne_zero hj (div_ne_zero one_ne_zero (chi_ne_zero h0 j _)))
  have hdim : z.dim + 1 = expectedDimension n S := by
    have hlt : finrank z.k (Der z.f (z.ker : Set (Y n b S))) < finrank z.k (Der z.f (ts n b S)) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun q => hd₁e ((q ▸ hd₁ :
        d₁ ∈ Der z.f (z.ker : Set (Y n b S))).2.2 e he))
    omega
  refine Or.inr ⟨hdim, w, hw, hd, fun v hv ne => ?_, ?_⟩
  ·
    by_contra hnv
    have hdv := hdeep v hv hnv
    obtain ⟨a', j', P', e', -, hj', hP', he', He'⟩ := hcond v hv hnv
    obtain ⟨d₂, hd₂, hd₂v, hd₂w⟩ := hone v hv j' hdv
    have h1 : d₁ e' = 0 := by rw [He' d₁ hd₁]; simp [hd₁v v hv hdv ne]
    have h2 : d₂ e' ≠ 0 := by
      rw [He' d₂ hd₂, Finset.sum_eq_single j' (fun i _ hi => by simp [hd₂v, hi]) (by simp), hd₂v, if_pos rfl]
      exact mul_ne_zero hP' (mul_ne_zero hj' (div_ne_zero one_ne_zero (chi_ne_zero h0 j' _)))
    have := key e he e' he' d₁ hd₁ d₂ hd₂
    rw [h1, zero_mul] at this
    exact mul_ne_zero hd₁e h2 this
  have hpair : ∀ a₁ a₂ : Fin (n + 1) → ℤ, ∏ i, z.pt.χ i (frob w) ^ a₁ i = 1 →
      ∏ i, z.pt.χ i (frob w) ^ a₂ i = 1 → ∀ x y, (a₁ x : z.k) * a₂ y = a₁ y * a₂ x := by
    intro a₁ a₂ h₁ h₂ x y
    obtain ⟨e₁, he₁, P₁, hP₁, H₁⟩ := frob_cond h0 a₁ _ h₁
    obtain ⟨e₂, he₂, P₂, hP₂, H₂⟩ := frob_cond h0 a₂ _ h₂
    obtain ⟨d, hd', hdw, -⟩ := hone w hw x hd
    obtain ⟨d', hd'', hdw', -⟩ := hone w hw y hd
    have hk := key e₁ he₁ e₂ he₂ d hd' d' hd''
    rw [H₁ d hd', H₁ d' hd'', H₂ d hd', H₂ d' hd''] at hk
    simp only [hdw, hdw', ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hk
    have := chi_ne_zero h0 x (frob w)
    have := chi_ne_zero h0 y (frob w)
    field_simp at hk
    linear_combination hk
  obtain ⟨i, l, hil, hcoll⟩ : ∃ i l, i < l ∧ z.pt.χ i (frob w) = z.pt.χ l (frob w) := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun i => z.pt.χ i (frob w) := fun x y q => by
      rcases lt_trichotomy x y with r | r | r
      · exact absurd q (hcon x y r)
      · exact r
      · exact absurd q.symm (hcon y x r)
    let M : Mat n z.k := Matrix.vandermonde fun i => z.pt.χ i (frob w) ^ b.deg w - 1
    have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
      (Matrix.det_vandermonde_ne_zero_iff.2 (sub_left_injective.comp ((deg_pow_injective hp).comp hinj))))
    obtain ⟨η₂, hη⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM (Pi.single j 1)
    obtain ⟨d₂, hd₂, H⟩ := hmove 0 fun v => if v = w then η₂ else 0
    obtain ⟨h2η, h2X, -⟩ := H w hw hd.not_wild
    simp only [if_pos, Pi.zero_apply, Matrix.zero_apply] at h2η h2X
    have h2τ : ∀ i, d₂ (((upt n b S).x (tau w)).y i i) = if i = j then 1 else 0 := by
      intro i
      rw [der_tau hd₂ h0 hd i (h2X i), ← Pi.single_apply, ← hη]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.vandermonde_apply, ← h2η, Function.comp_apply]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    obtain ⟨e₂, he₂, P₂, hP₂, H₂⟩ := frob_cond h0 a (tau w) ((rel_iff hd a).1 ha _ (tau_mem hd.not_wild))
    have h21 : d₂ e = 0 := by rw [He d₂ hd₂]; simp [h2X]
    have h22 : d₂ e₂ ≠ 0 := by
      rw [H₂ d₂ hd₂, Finset.sum_eq_single j (fun i _ hi => by simp [h2τ, hi]) (by simp), h2τ, if_pos rfl]
      exact mul_ne_zero hP₂ (mul_ne_zero hj (div_ne_zero one_ne_zero (chi_ne_zero h0 j _)))
    have := key e he e₂ he₂ d₁ hd₁ d₂ hd₂
    rw [h21, mul_zero] at this
    exact mul_ne_zero hd₁e h22 this
  have hr : ∏ x, z.pt.χ x (frob w) ^ rootVec i l x = 1 := by
    simp only [rootVec, Pi.sub_apply, zpow_sub₀ (chi_ne_zero h0 _ _), Finset.prod_div_distrib]
    simp [Pi.single_apply, hcoll, chi_ne_zero h0]
  have hri : rootVec i l i = 1 := by simp [rootVec, hil.ne]
  have huniq : ∀ a : Fin (n + 1) → ℤ, ∏ x, z.pt.χ x (frob w) ^ a x = 1 → a = a i • rootVec i l := by
    intro a ha
    by_contra hne
    have h' : ∏ x, z.pt.χ x (frob w) ^ (a - a i • rootVec i l) x = 1 := by
      simp only [Pi.sub_apply, zpow_sub₀ (chi_ne_zero h0 _ _), Finset.prod_div_distrib, ha, Pi.smul_apply,
        smul_eq_mul, mul_comm (a i), _root_.zpow_mul, Finset.prod_zpow, hr, _root_.one_zpow, div_one]
    obtain ⟨c, a', hc, hc0, ha', x, hx⟩ :=
      exists_primitive hp {frob w} _ _ le_rfl (sub_ne_zero.2 hne) (fun g hg => by rwa [Set.mem_singleton_iff.1 hg])
    have hci : a' i = 0 := by
      have := congrFun hc i
      simp [hri, hc0] at this
      exact this
    have := hpair a' (rootVec i l) (ha' _ rfl) hr x i
    simp [hri, hci] at this
    exact hx this
  refine ⟨i, l, hil, fun a => ⟨fun ha => ⟨a i, huniq a (hfrob w hd a ha)⟩, ?_⟩, ?_⟩
  · rintro ⟨m, rfl⟩
    refine (rel_iff hd _).2 fun g hg => ?_
    have hg' := collides_of_frob h0 hd hcoll g hg
    simp only [Pi.smul_apply, smul_eq_mul, mul_comm m, _root_.zpow_mul, Finset.prod_zpow]
    rw [show ∏ x, z.pt.χ x g ^ rootVec i l x = 1 from ?_, _root_.one_zpow]
    simp only [rootVec, Pi.sub_apply, zpow_sub₀ (chi_ne_zero h0 _ _), Finset.prod_div_distrib]
    simp [Pi.single_apply, hg', chi_ne_zero h0]
  intro s
  let y₀ : Mat n z.k := (z.pt.x (frob w)).y
  let χ := z.pt.χ i (frob w)
  let M : Mat n z.k := proj s y₀ - χ • 1
  show M.rank = n
  have hMtri : M ∈ tri n z.k s := sub_mem (proj_mem s y₀) (Submodule.smul_mem _ _ fun x y hxy => by
    rw [Matrix.one_apply_ne]; rintro rfl; cases s <;> simp [Out] at hxy)
  have hMul_scalar_diag_apply : ∀ x, M x x = z.pt.χ x (frob w) - χ := fun x => by
    have : ¬ Out s x x := by cases s <;> simp [Out]
    simp [M, proj, this, y₀, GPt.χ]
  have hub : M.rank ≤ n := by
    by_contra hc
    have h1 := M.rank_le_card_height
    rw [Fintype.card_fin] at h1
    have hu : LinearIndependent z.k M.row := linearIndependent_iff_card_eq_finrank_span.2 (by
      rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin]; omega)
    have hu' := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hu))
    apply hu'
    have hz0 : M i i = 0 := by rw [hMul_scalar_diag_apply i, sub_self]
    cases s
    · rw [Matrix.det_of_isLowerTriangular M fun a c h => hMtri a c (by simpa [Out] using h)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz0
    · rw [Matrix.det_of_isUpperTriangular fun a c h => hMtri a c (by simpa [Out] using h)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz0
  refine le_antisymm hub (not_lt.1 fun hlt => ?_)
  obtain ⟨P, Q, hPQ, hout, hset⟩ : ∃ P Q : Fin (n + 1), P ≠ Q ∧ ¬ Out s P Q ∧ (P = i ∧ Q = l ∨ P = l ∧ Q = i) := by
    cases s
    · exact ⟨l, i, hil.ne', by simp [Out, hil.le], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, l, hil.ne, by simp [Out, hil.le], Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨d₂, hd₂, H⟩ := hmove (fun v => if v = w then Matrix.single P Q 1 else 0) 0
  obtain ⟨-, h2X, m, h2y⟩ := H w hw hd.not_wild
  simp only [if_pos] at h2X h2y
  have h2X' : ∀ x, d₂ (((upt n b S).x (frob w)).y x x) = 0 := fun x => by
    rw [h2X x, Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact hPQ rfl
  let N : Mat n (Y n b S) := proj s ((upt n b S).x (frob w)).y - ((upt n b S).x (frob w)).y i i • 1
  have hNf : N.map z.f = M := by
    ext x y
    simp only [N, M, χ, y₀, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, proj,
      Matrix.of_apply, map_sub, map_mul, Matrix.one_apply]
    rw [apply_ite z.f, apply_ite z.f, map_zero, map_one]
    rfl
  have hadj : N.adjugate P Q ∈ z.ker := by
    have := RingHom.map_adjugate z.f N
    simp only [RingHom.mapMatrix_apply, hNf, adjugate_eq_zero_of_rank_lt M hlt] at this
    exact congrFun (congrFun this P) Q
  have hval : d₂ (N.adjugate P Q) = -∏ x, if x = P ∨ x = Q then 1 else M x x := by
    have h1 := congrFun (congrFun (RingHom.map_adjugate (dual hd₂) N) P) Q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h1
    rw [← snd_dual hd₂, h1]
    refine snd_adjugate s M hMtri hlt hPQ (proj s m) (N.map (dual hd₂)) ?_ ?_
    · rw [← hNf, Matrix.map_map]
      ext x y
      exact fst_dual hd₂ _
    · have hm : proj s (((upt n b S).x (frob w)).y.map d₂) =
          Matrix.single P Q 1 + (proj s m * proj s y₀ - proj s y₀ * proj s m) := by
        rw [h2y, proj_add, algebraCommutator, proj_sub, proj_twistedMul_zero, proj_twistedMul_zero]
        congr 1
        ext x y
        simp only [proj, Matrix.of_apply, Matrix.single_apply]
        split_ifs with a b
        · obtain ⟨rfl, rfl⟩ := b; exact absurd a hout
        all_goals rfl
      have hs : proj s m * M - M * proj s m = proj s m * proj s y₀ - proj s y₀ * proj s m := by
        simp [M, mul_sub, sub_mul]
      rw [hs, ← hm, ← proj_map s _ d₂ (der_zero hd₂)]
      ext x y
      simp only [N, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, snd_dual, der_sub hd₂,
        Matrix.one_apply]
      split_ifs with q
      · rw [mul_one, h2X', sub_zero]
      · rw [mul_zero, der_zero hd₂, sub_zero]
  obtain ⟨e₁, he₁, P₁, hP₁, H₁⟩ := frob_cond h0 (rootVec i l) _ hr
  obtain ⟨d, hd', hdw, -⟩ := hone w hw i hd
  have hde : d e₁ ≠ 0 := by
    rw [H₁ d hd', Finset.sum_eq_single i (fun x _ hx => by simp [hdw, hx]) (by simp), hdw, if_pos rfl, hri]
    simpa using ⟨hP₁, chi_ne_zero h0 i (frob w)⟩
  have h2e : d₂ e₁ = 0 := by rw [H₁ d₂ hd₂]; simp [h2X']
  have := key e₁ he₁ _ hadj d hd' d₂ hd₂
  rw [h2e, mul_zero, hval] at this
  refine mul_ne_zero hde (neg_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun x _ => ?_)) this
  split_ifs with hx
  · exact one_ne_zero
  rw [hMul_scalar_diag_apply x, sub_ne_zero]
  intro q
  have hxi : x ≠ i := by rintro rfl; rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx
  have hxl : x ≠ l := by rintro rfl; rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx
  have h3 := huniq (rootVec x i) (by
    simp only [rootVec, Pi.sub_apply, zpow_sub₀ (chi_ne_zero h0 _ _), Finset.prod_div_distrib]
    simp [Pi.single_apply, χ, q, chi_ne_zero h0])
  have h4 := congrFun h3 x
  simp [rootVec, hxi, hxl] at h4

end ArtinAllFieldsProofs.YDeep1
