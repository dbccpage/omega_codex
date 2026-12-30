import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ResidueAxis
noncomputable section
namespace ArtinSoluble.G.Base
open R Setting.PointWeights

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D) {v z z₀ : Place p} {ι ι' σ : Type} {w : ι → Place p} {c : ι → ι}
  {w' : ι' → Place p} {c' : ι' → ι'} {F T : Set (Place p)} {γ : 𝔾 p}

variable (D) in
theorem isFld_K : IsFld D D.K := ⟨.K, fun _ => D.conj_mem_K D.c_mem_F⟩

theorem bdd_union (h : Bdd F) (h' : Bdd T) : Bdd (F ∪ T) := by rw [Bdd, Set.image_union]; exact Set.Finite.union h h'

theorem bdd_range [Finite ι] (w : ι → Place p) : Bdd (Set.range w) := (Set.finite_range w).image _

theorem prime_eq {L : Subgroup (𝔾 p)} (h : v ∈ z.prime L) : v.prime L = z.prime L := by
  obtain ⟨g, hg, rfl⟩ := h
  ext x
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a * g, mul_mem ha hg, by rwa [mul_smul]⟩, fun ⟨a, ha, e⟩ => ⟨a * g⁻¹, mul_mem ha (inv_mem hg), by simpa [mul_smul]⟩⟩

variable (D) in
structure Norm (w : ι → Place p) (c : ι → ι) : Prop where
  line : ∀ i, Line D (w i)
  distinct : Distinct D.K w
  norm : ∀ i, ∃ n ∈ D.N, n • w (c i) = D.c • w i

theorem Norm.lines (h : Norm D w c) : Lines D D.K w c :=
  ⟨h.line, fun i => I_le (h.line i), h.distinct, fun i => let ⟨n, hn, e⟩ := h.norm i; ⟨n, D.N_le_K hn, e⟩⟩

theorem Norm.invol (h : Norm D w c) : Function.Involutive c := h.lines.invol (isFld_K D)

theorem Norm.sum (h : Norm D w c) (h' : Norm D w' c') (n : ∀ a, New (Set.range w) (w' a)) : Norm D (Sum.elim w w') (Sum.map c c') :=
  have := h.lines.sum h'.lines n
  ⟨this.line, this.distinct, by rintro (i | i); exacts [h.norm i, h'.norm i]⟩

theorem Norm.comp (h : Norm D w c) {f : ι' → ι} (hf : Function.Injective f) (e : ∀ i, f (c' i) = c (f i)) : Norm D (w ∘ f) c' :=
  ⟨fun _ => h.line _, fun _ _ x => hf (h.distinct _ _ x), fun i => by simpa [e] using h.norm (f i)⟩

theorem exists_mem_smul_eq_conj_smul (q : D.Probe) : ∃ n ∈ D.N, n • q.w = D.c • q.w := by
  obtain ⟨n, hn, e⟩ := q.c_fixes
  exact ⟨D.c * D.c * n, mul_mem D.c_sq hn, by rw [mul_assoc, mul_smul, Place.mem_D.mp e]⟩

theorem exists_norm (h : Lines D D.K w c) : ∃ u : ι → Place p, Norm D u c ∧ ∀ i, w i ∈ (u i).prime D.K := by
  classical
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hc := h.invol (isFld_K D)
  choose q hq using fun i hi => (h.line i).exists_probe_mem_prime_of_inert (isFld_K D) ((h.inert_iff i).mpr hi)
  let u := fun i => if e : c i = i then (q i e).w else if i < c i then w i else D.c • w (c i)
  have hu : ∀ i, u i ∈ (w i).prime D.K := fun i => by
    simp only [u]; split_ifs
    exacts [hq _ _, Place.mem_prime_self _ _, by simpa [hc i] using h.conj (c i)]
  have hw : ∀ i, w i ∈ (u i).prime D.K := fun i => prime_eq (hu i) ▸ Place.mem_prime_self _ _
  refine ⟨u, ⟨fun i => ?_, fun i j e => h.distinct i j (by rw [← prime_eq (hu i), ← prime_eq e]; exact hw j), fun i => ?_⟩, hw⟩
  · obtain ⟨g, hg, e⟩ := hu i
    exact e ▸ (h.line i).smul (D.setting_le_conjugationFixedField hg)
  · rcases lt_trichotomy (c i) i with e | e | e
    · exact ⟨_, D.c_sq, by simp [u, hc i, e, e.ne, e.ne', e.not_gt, mul_smul]⟩
    · rw [e]; simpa [u, e] using exists_mem_smul_eq_conj_smul (q i e)
    · exact ⟨1, one_mem _, by simp [u, hc i, e, e.ne, e.ne', e.not_gt]⟩

variable (D) in
def pairs (z : σ → Place p) : σ ⊕ σ → Place p := Sum.elim z fun s => D.c • z s

theorem exists_new_family [Finite σ] {P : σ → Place p → Prop} (h : ∀ s F, Bdd F → ∃ z, P s z ∧ New F z) (hF : Bdd F) :
    ∃ z : σ → Place p, (∀ s, P s (z s) ∧ New F (z s)) ∧ ∀ s t, (z s).char = (z t).char → s = t := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨z, a, b⟩ := ih (P := P ∘ e) fun s => h (e s)
    exact ⟨z ∘ e.symm, fun s => by simpa using a (e.symm s), fun s t x => e.symm.injective (b _ _ x)⟩
  | h_empty => exact ⟨(·.elim), (·.elim), (·.elim)⟩
  | h_option ih =>
    obtain ⟨z, a, b⟩ := ih (P := P ∘ some) fun s => h (some s)
    obtain ⟨y, hy, n⟩ := h none _ (bdd_union hF (bdd_range z))
    refine ⟨(·.elim y z), by rintro (_ | s); exacts [⟨hy, fun v hv => n v (.inl hv)⟩, a s], ?_⟩
    rintro (_ | s) (_ | t) e
    exacts [rfl, (n _ (.inr ⟨t, rfl⟩) e.symm).elim, (n _ (.inr ⟨s, rfl⟩) e).elim, congrArg _ (b s t e)]

theorem norm_pairs {z : σ → Place p} (l : ∀ s, Line D (z s)) (hg : ∀ s, D.Good (z s)) (d : ∀ s t, (z s).char = (z t).char → s = t) :
    Norm D (pairs D z) Sum.swap := by
  refine ⟨by rintro (s | s); exacts [l s, (l s).smul D.conjugation_mem_conjugationFixedField], ?_,
    by rintro (s | s); exacts [⟨1, one_mem _, one_smul _ _⟩, ⟨_, D.c_sq, mul_smul _ _ _⟩]⟩
  rintro (s | s) (t | t) ⟨g, h, e⟩ <;> obtain rfl := d s t (by simpa [pairs] using congrArg Place.char e)
  exacts [rfl, ((hg s).c_notMem_prime ⟨g, h, e⟩).elim, ((hg s).c_notMem_prime ⟨g⁻¹, inv_mem h, inv_smul_eq_iff.mpr e.symm⟩).elim, rfl]

theorem new_pairs {z : σ → Place p} (n : ∀ s, New F (z s)) : ∀ a, New F (pairs D z a) := by
  rintro (s | s) v hv <;> simpa [pairs] using n s v hv

theorem exists_line {g : 𝔾 p} (h1 : g ∈ D.K1) (he : eps p g = 1) (hg : D.IsNontrivialInGamma g) (hi : Function.Injective (D.ξ · g)) (hF : Bdd F) :
    ∃ z, Line D z ∧ D.Good z ∧ New F z ∧ C.φ z ∈ D.K1 ∧ (∀ j, D.ξ j (C.φ z) = D.ξ j g) ∧
      ∀ x ∈ D.F, x * (g⁻¹ * C.φ z) * x⁻¹ ∈ ramKer D.K F := by
  let T := Place.char ⁻¹' (Place.char '' (F ∪ D.pR) : Set _) ∩ (Set.univ : Set (Place p))
  have hsub : F ∪ D.pR ⊆ T := fun v hv => ⟨⟨v, hv, rfl⟩, trivial⟩
  have hT : IsLevel D.K T := ⟨⟨fun x _ v hv => by simpa [T] using hv,
    Set.Finite.subset (bdd_union hF D.isGoodModulus_basePlaces.finite) (by rintro _ ⟨v, hv, rfl⟩; exact hv.1)⟩, fun v hv => hsub (.inr (.inl hv))⟩
  obtain ⟨z, τ, φ, hq, hz, hzT, hφ⟩ := Nine.exists_prime hT (g := ⟨g, hg.1⟩) he hg.2
  have key : ∀ φ, g⁻¹ * φ ∈ ramKer D.K T → φ ∈ D.K1 ∧ ∀ j, D.ξ j φ = D.ξ j g := fun φ h => by
    have := wt_ramKer (D := D) (ramKer_mono le_rfl hT.pPlaces_subset h)
    rw [← mul_inv_cancel_left g φ]
    exact ⟨mul_mem h1 (this 0).1, fun j => by rw [D.ξ_mul_K1 hg.1 (this 0).1]; exact mul_eq_left.mpr (congrArg Prod.fst (this j).2)⟩
  have l : Line D z := ⟨hq.deep, fun h => hzT (hsub (.inr (.inr h))), .inr ⟨hz, φ, hq.isFrob, .inl ⟨(key _ hφ).1, by simpa only [(key _ hφ).2]⟩⟩⟩
  have h : g⁻¹ * C.φ z ∈ ramKer D.K T := by
    simpa [mul_assoc] using mul_mem hφ (I_le_ramKer _ hzT (hq.isFrob.isFrob_iff.mp (C.isDeep l).isFrob))
  refine ⟨z, l, hz, fun v hv e => hzT ⟨⟨v, .inl hv, e⟩, trivial⟩, (key _ h).1, (key _ h).2, fun x hx => ?_⟩
  refine (ramKer_le_iff (L := (ramKer D.K F).comap (MulAut.conj x).toMonoidHom) hT.stable
    ((isClosed_ramKer _ _).preimage (IsTopologicalGroup.continuous_conj x))).mpr (fun v hv y hy => ?_) h
  exact I_le_ramKer (w := x • v) _ (fun e => hv ⟨⟨_, .inl e, by simp⟩, trivial⟩) ⟨Place.conj_mem_I_smul.mpr hy.1, D.conj_mem_K hx hy.2⟩

structure Test (z₀ : Place p) : Prop where
  line : Line D z₀
  good : D.Good z₀
  K1 : C.φ z₀ ∈ D.K1
  inj : Function.Injective (D.ξ · (C.φ z₀))
  prod : ∀ k, ∏ j, D.ξ j (C.φ z₀) ≠ D.ξ k (C.φ z₀) ^ p

theorem exists_test (hF : Bdd F) : ∃ z₀, Test C z₀ ∧ New F z₀ := by
  obtain ⟨x, hx, h⟩ := Nine.exists_ξ_eq_pow D
  have hp : p.Prime := Fact.out
  have inj := injective_pow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_of_isMulTorsionFree hx)
  obtain ⟨g, h1, he, hξ⟩ := h fun j => p * j.val + if j = 0 then 1 else 0
  have a : ∀ i j, i ≠ j → D.ξ i g / D.ξ j g ≠ 1 := fun i j n e => n (ZMod.val_injective p (by
    rw [div_eq_one, hξ, hξ] at e
    have := congrArg (· / p) (inj e)
    simpa only [Nat.mul_add_div hp.pos, apply_ite (· / p), Nat.div_eq_of_lt hp.one_lt, Nat.zero_div, ite_self, add_zero] using this))
  have b : ∀ k, (∏ j, D.ξ j g) / D.ξ k g ^ p ≠ 1 := fun k e => by
    simp only [div_eq_one, hξ, Finset.prod_pow_eq_pow_sum, ← pow_mul] at e
    simpa using congrArg (Nat.cast : ℕ → ZMod p) (inj e)
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨y, y1, ye, rfl⟩ := D.exists_toΓ_eq t
  obtain ⟨n, n1, n2, n3⟩ := ((Nine.eventually_ne (g := D.toΓ g) (.inr ht)).and
    ((Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun n =>
      Nine.eventually_ne (z := D.ξ i y / D.ξ j y) (.inl (a i j n))).and
    (Filter.eventually_all.mpr fun k => Nine.eventually_ne (z := (∏ j, D.ξ j y) / D.ξ k y ^ p) (.inl (b k))))).exists
  have e : ∀ j, D.ξ j (g * y ^ n : D.GK) = D.ξ j g * D.ξ j y ^ n := fun j =>
    (D.ξ_mul_K1 g.2 (pow_mem y1 n) j).trans (congrArg _ (congrArg Prod.fst (wt_pow j y1 n)))
  simp only [div_pow, div_mul_div_comm, div_ne_one] at n2 n3
  have hi : Function.Injective (D.ξ · (g * y ^ n : D.GK)) := fun i j h => by_contra fun n => n2 i j n (by simpa only [e] using h)
  obtain ⟨z, l, hz, hn, z1, zξ, -⟩ := exists_line C (g := (g * y ^ n : D.GK)) (mul_mem h1 (pow_mem y1 n)) (by simp [he, ye])
    ⟨(g * y ^ n).2, by rwa [← map_pow, ← map_mul] at n1⟩ hi hF
  refine ⟨z, ⟨l, hz, z1, by simpa only [zξ], fun k => ?_⟩, hn⟩
  simpa only [zξ, e, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, pow_right_comm _ n p] using n3 k

structure Near (T : Set (Place p)) (γ : 𝔾 p) (v z : Place p) : Prop where
  line : Line D z
  good : D.Good z
  new : New T z
  K1 : C.φ z ∈ D.K1
  frob : (γ * C.φ v)⁻¹ * C.φ z ∈ ramKer D.K T
  rt : rt C z = rt C v
  idx : idx C z = idx C v

theorem xi_eq_one_of_mem (h : γ ∈ CommutatorKernelV D) (j) : D.ξ j γ = 1 := congrArg Prod.fst (h.2 j)

theorem eps_eq_one_of_mem (h : γ ∈ CommutatorKernelV D) : eps p γ = 1 := h.1.2 _ ((eps p).toMonoidHom.comp (Subgroup.subtype _))

theorem conj_mem_of_mem (h : γ ∈ CommutatorKernelV D) : D.c * γ * D.c⁻¹ ∈ CommutatorKernelV D :=
  ⟨conj_mem_Ab D.c_mem_F h.1, fun j => by rw [wt_c _ (D.K1_le_K h.1.1), h.2, inv_one]⟩

variable {C}

theorem Test.exists_near (h : Test C z₀) (hγ : γ ∈ CommutatorKernelV D) (hT : Bdd T) (hF : Bdd F) :
    ∃ z, (Near C T γ z₀ z ∧ Near C T (D.c * γ * D.c⁻¹) (D.c • z₀) (D.c • z)) ∧ New F z := by
  have hφ := (C.isDeep h.line).isFrob
  have h1 := mul_mem hγ.1.1 h.K1
  have hw : ∀ j, D.wt j (γ * C.φ z₀) = D.wt j (C.φ z₀) := fun j => by rw [wt_mul_K1 _ (D.K1_le_K hγ.1.1) h.K1, hγ.2, one_mul]
  have hξ : ∀ j, D.ξ j (γ * C.φ z₀) = D.ξ j (C.φ z₀) := fun j => congrArg Prod.fst (hw j)
  obtain ⟨z, l, hz, hn, z1, zξ, hr⟩ := exists_line C h1 (by rw [map_mul, eps_eq_one_of_mem hγ, one_mul]; exact h.line.deep.2 ⟨hφ.mem_D, hφ.mem⟩)
    (by rw [goodElt_iff 0 (D.K1_le_K h1), hw, ← goodElt_iff 0 hφ.mem]; exact (D.good_iff h.good.1 hφ).mp h.good)
    (by simpa only [hξ] using h.inj) (bdd_union hT hF)
  simp only [hξ] at zξ
  have a : rt C z = rt C z₀ := Units.ext (C.root_congr l h.line (by
    rw [C.I.laws.H_axis _ (notMem_exceptionalPlaces_of_line l) _ (isFrob_fr C l), C.I.laws.H_axis _ (notMem_exceptionalPlaces_of_line h.line) _ (isFrob_fr C h.line),
      MatRep.map_apply, MatRep.map_apply, D.V_K1 _ ((coe_fr C l).symm ▸ z1), D.V_K1 _ ((coe_fr C h.line).symm ▸ h.K1)]
    simp only [coe_fr C l, coe_fr C h.line, zξ]))
  have b : idx C z = idx C z₀ := h.inj (θ_injective C (by simp only []; rw [← zξ, (isIdx C l).val, a, (isIdx C h.line).val]))
  replace hr := fun x hx => ramKer_mono le_rfl Set.subset_union_left (hr x hx)
  refine ⟨z, ⟨⟨l, hz, fun v hv => hn v (.inl hv), z1, by simpa using hr 1 (one_mem _), a, b⟩,
    l.smul D.conjugation_mem_conjugationFixedField, (D.good_smul D.c_mem_F).mpr hz, fun v hv => by simpa using hn v (.inl hv), ?_, ?_,
    by rw [root_conj_smul_eq_inv C l, root_conj_smul_eq_inv C h.line, a], by rw [idx_c C l, idx_c C h.line, b]⟩, fun v hv => hn v (.inr hv)⟩
  · rw [C.φ_smul l _ D.conjugation_mem_conjugationFixedField]; exact D.conj_mem_K1 D.c_mem_F z1
  · rw [C.φ_smul l _ D.conjugation_mem_conjugationFixedField, C.φ_smul h.line _ D.conjugation_mem_conjugationFixedField]; simpa [mul_assoc] using hr _ D.c_mem_F

theorem Test.exists_family (h : Test C z₀) [Finite σ] (γ : σ → 𝔾 p) (hγ : ∀ s, γ s ∈ CommutatorKernelV D) (hT : Bdd T) :
    ∃ z : σ → Place p, Norm D (pairs D z) Sum.swap ∧
      ∀ s, Near C T (γ s) z₀ (z s) ∧ Near C T (D.c * γ s * D.c⁻¹) (D.c • z₀) (D.c • z s) := by
  obtain ⟨z, a, b⟩ := exists_new_family (fun s F hF => h.exists_near (hγ s) hT hF) hT
  exact ⟨z, norm_pairs (fun s => (a s).1.1.line) (fun s => (a s).1.1.good) b, fun s => (a s).1⟩

end ArtinSoluble.G.Base
