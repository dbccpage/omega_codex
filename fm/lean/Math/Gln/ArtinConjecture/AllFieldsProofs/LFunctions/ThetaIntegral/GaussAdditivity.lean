import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaIntegralAdditivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix ComplexOrder
open NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.L.Op (IsThetaAdmissible IsTame Kill IsLattice IsForm away)
open ArtinSoluble.Z.K (Af Pl idem psi box coset schwartz)
open ArtinSoluble.Z.K.Ad (diag boxGrp)
namespace ArtinAllFieldsLemmas.GaussThetaIntegralAdditivity
variable {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n]

theorem isLattice_comap (S : AddSubgroup (n → Af k)) (hc : IsCompact (S : Set (n → Af k)))
    (ho : IsOpen (S : Set (n → Af k))) : IsLattice (S.comap diag) where
  fg := Submodule.fg_iff_addSubgroup_fg _ |>.1 (ArtinSoluble.Z.K.Ad.isLattice S hc ho).fg
  full x := by
    obtain ⟨m, m0, h⟩ := ArtinSoluble.Z.K.Ad.absorb (isCompact_singleton (x := diag x)) (ho.mem_nhds S.zero_mem)
    refine ⟨m, m0, ?_⟩
    show diag (m • x) ∈ S
    rw [map_nsmul]; exact h _ rfl

theorem isTame {φ : (n → Af k) → ℂ} (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    IsTame 1 (φ ∘ diag) := by
  obtain ⟨M, M0, hM⟩ := ArtinSoluble.Z.K.exists_subset_box h2.isCompact
  have ne : (M : k)⁻¹ ≠ 0 := by simpa
  refine ⟨⟨_, isLattice_comap (boxGrp n univ (M : k)⁻¹) (ArtinSoluble.Z.K.isCompact_box _ _) (ArtinSoluble.Z.K.isClopen_box _ _ ne).2,
    fun x hx => ⟨0, by rw [pow_zero, one_smul]; exact hM (subset_tsupport φ hx)⟩⟩, ?_⟩
  have ev : ∀ᶠ a in 𝓝 (0 : n → Af k), ∀ s ∈ tsupport φ, φ (s + a) = φ s ∧ φ (s - a) = φ s := by
    refine h2.isCompact.eventually_forall_of_forall_eventually fun s _ => ?_
    have o : IsOpen {q : (n → Af k) × (n → Af k) | φ (q.2 + q.1) = φ q.2 ∧ φ (q.2 - q.1) = φ q.2} := by
      have lc : IsLocallyConstant fun q : (n → Af k) × (n → Af k) => (φ (q.2 + q.1), φ (q.2 - q.1), φ q.2) :=
        (h1.comp_continuous (by fun_prop)).prodMk ((h1.comp_continuous (by fun_prop)).prodMk (h1.comp_continuous (by fun_prop)))
      exact lc {r | r.1 = r.2.2 ∧ r.2.1 = r.2.2}
    exact o.mem_nhds (by simp)
  obtain ⟨m, m0, hm⟩ := (ArtinSoluble.Z.K.hasBasis_box (0 : n → Af k)).eventually_iff.1 ev
  refine ⟨(boxGrp n univ (m : k)).comap diag,
    isLattice_comap _ (ArtinSoluble.Z.K.isCompact_box _ _) (ArtinSoluble.Z.K.isClopen_box _ _ (Nat.cast_ne_zero.2 m0)).2, ?_⟩
  rintro a ⟨r, ha⟩ x
  rw [one_pow, one_smul] at ha
  have hs := hm (show diag a ∈ box univ 0 (m : k) from ha)
  show φ (diag (x + a)) = φ (diag x)
  rw [map_add]
  by_cases c : diag x ∈ tsupport φ
  · exact (hs _ c).1
  by_cases c' : diag x + diag a ∈ tsupport φ
  · simpa using (hs _ c').2.symm
  · rw [image_eq_zero_of_notMem_tsupport c, image_eq_zero_of_notMem_tsupport c']

theorem kill {V : Type} [AddCommGroup V] [Module k V] {φ : V → ℂ} (ht : IsTame 1 φ) {χ : ℂ} (χ1 : χ ≠ 1) {v : V}
    (hv : ∀ x, φ (x + v) = χ * φ x) : ∃ c ≠ 0, Kill c (⊤ : Submodule k V) φ := by
  obtain ⟨L, hL, per⟩ := ht.per
  obtain ⟨N, N0, hN⟩ := hL.full v
  have hp : Function.Periodic φ (N • v) := per _ ⟨0, by simpa using hN⟩
  refine ⟨N, N0, 1, 1, fun _ => v, fun i => ⟨trivial, by simpa using hp⟩, fun x => ?_⟩
  have pw : ∀ (a : ℕ) (y : V), φ (y + a • v) = χ ^ a * φ y := by
    intro a; induction a with
    | zero => simp
    | succ a ih => intro y; rw [succ_nsmul, ← add_assoc, hv, ih, pow_succ]; ring
  simp only [Fin.sum_univ_one, pw]
  rw [← Finset.sum_mul, Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (N ^ 1))) (fun a => χ ^ (a 0 : ℕ))
    (fun b => χ ^ (b : ℕ)) (fun a => rfl), Fin.sum_univ_eq_sum_range (fun b => χ ^ b) (N ^ 1), geom_sum_eq χ1, pow_one]
  have e := (pw N x).symm.trans (hp x)
  rw [div_mul_eq_mul_div, sub_mul, e, one_mul, sub_self, zero_div]

variable {p : ℕ} [Fact p.Prime] (X : ArtinSoluble.Z.K.CMTypeData k p) [DecidableEq n] (G : ArtinSoluble.Z.K.Config k n) (hG : G.Fits X)
  (x : n → Af k) {m : ℕ} (hm : m ≠ 0) (hb : box .univ x (m : k) ⊆ G.supp)

include hG hb in
theorem schwartz_origin : schwartz (insert G.w₂ X.conn) x m 0 = 0 := by
  refine Set.indicator_of_notMem (fun h => G.Z_zero ?_) _
  have hy : idem {G.w₁}ᶜ • x ∈ box univ x (m : k) := fun i w _ => by
    change Valued.v (ArtinSoluble.Z.K.Ad.ev w (idem {G.w₁}ᶜ * x i) - ArtinSoluble.Z.K.Ad.ev w (x i)) ≤ _
    rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
    by_cases e : w = G.w₁
    · subst e
      have : Valued.v (ArtinSoluble.Z.K.Ad.ev G.w₁ 0 - ArtinSoluble.Z.K.Ad.ev G.w₁ (x i)) ≤ G.w₁.valuation k (m : k) :=
        h.1 i G.w₁ (fun h' => h'.elim hG.2.2 hG.1)
      rw [map_zero] at this
      simp only [show G.w₁ ∉ ({G.w₁}ᶜ : Set (Pl k)) from fun h => h rfl, if_false, zero_mul]
      exact this
    · simp [e]
  have := (hb hy).1
  convert this using 1
  funext i
  change 0 = ArtinSoluble.Z.K.Ad.ev G.w₁ (idem {G.w₁}ᶜ * x i)
  simp [ArtinSoluble.Z.K.Ad.ev_idem]

include hm hb in
theorem schwartz_shift : ∃ χ : ℂ, χ ≠ 1 ∧ ∃ v : n → k,
    ∀ l, schwartz (insert G.w₂ X.conn) x m (l + diag v) = χ * schwartz (insert G.w₂ X.conn) x m l := by
  set P := insert G.w₂ X.conn with hP
  have nS : idem P • x ∉ boxGrp n univ (m : k) := fun h => G.Y_zero (by
    have hy : idem {G.w₂}ᶜ • x ∈ box univ x (m : k) := fun i w _ => by
      change Valued.v (ArtinSoluble.Z.K.Ad.ev w (idem {G.w₂}ᶜ * x i) - ArtinSoluble.Z.K.Ad.ev w (x i)) ≤ _
      rw [map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
      by_cases e : w = G.w₂
      · subst e
        have h' := ArtinSoluble.Z.K.Ad.mem_box.1 h i G.w₂ trivial
        simpa [ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem, P, Valuation.map_neg] using h'
      · simp [e]
    have := (hb hy).2
    convert this using 1
    funext i
    change 0 = ArtinSoluble.Z.K.Ad.ev G.w₂ (idem {G.w₂}ᶜ * x i)
    simp [ArtinSoluble.Z.K.Ad.ev_idem])
  obtain ⟨u, hu, ux⟩ : ∃ u, (∀ t ∈ boxGrp n univ (m : k), psi k (u ⬝ᵥ t) = 1) ∧ psi k (u ⬝ᵥ (idem P • x)) ≠ 1 := by
    by_contra hh
    push Not at hh
    exact nS ((ArtinSoluble.Z.K.perp (boxGrp n univ (m : k)) (ArtinSoluble.Z.K.isCompact_box _ _)
      (ArtinSoluble.Z.K.isClopen_box _ _ (Nat.cast_ne_zero.2 hm)).2).2.2 _ hh)
  let f : (n → Af k) → ℂ := fun l => psi k (-(idem P * (x ⬝ᵥ l)))
  have mem_t : idem P • u ∈ coset P 0 m := by
    refine ⟨fun i w hw => ?_, fun t ht => ?_⟩
    · have hw' : w ∉ P := hw
      change Valued.v (ArtinSoluble.Z.K.Ad.ev w (idem P * u i) - ArtinSoluble.Z.K.Ad.ev w 0) ≤ _
      simp [ArtinSoluble.Z.K.Ad.ev_idem, hw']
    · have : idem P • t ∈ boxGrp n univ (m : k) := fun i w _ => by
        change Valued.v (ArtinSoluble.Z.K.Ad.ev w (idem P * t i) - ArtinSoluble.Z.K.Ad.ev w 0) ≤ _
        by_cases hw : w ∈ P
        · simpa [ArtinSoluble.Z.K.Ad.ev_idem, hw, ArtinSoluble.Z.K.Ad.val_eq] using ArtinSoluble.Z.K.Ad.mem_box.1 ht i w trivial
        · simp [ArtinSoluble.Z.K.Ad.ev_idem, hw]
      rw [← hu _ this, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm t u,
        ArtinSoluble.Z.K.Ad.idem_idem]
  have ne : f (idem P • u) ≠ 1 := by
    intro e
    apply ux
    simp only [f, dotProduct_smul, smul_eq_mul, ArtinSoluble.Z.K.Ad.idem_idem, AddChar.map_neg_eq_inv, inv_eq_one] at e
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]; exact e
  have lc : IsLocallyConstant f := ArtinSoluble.Z.K.psi_const.comp_continuous (by fun_prop)
  obtain ⟨v, hv, hv'⟩ := ArtinSoluble.Z.K.Ad.dense_diag.exists_mem_open
    ((ArtinSoluble.Z.K.isSchwartz_schwartz P 0 hm).2.1.inter (lc {z | z ≠ 1})) ⟨_, mem_t, ne⟩
  refine ⟨f (diag v), hv', v, fun l => ?_⟩
  have mem : l + diag v ∈ coset P x m ↔ l ∈ coset P x m := by
    have hv2 : diag v ∈ boxGrp n Pᶜ (m : k) := hv.1
    have b : l + diag v ∈ box Pᶜ x (m : k) ↔ l ∈ box Pᶜ x (m : k) := by
      rw [← ArtinSoluble.Z.K.Ad.sub_mem_box, ← ArtinSoluble.Z.K.Ad.sub_mem_box (y := l), add_sub_right_comm]
      exact (boxGrp n Pᶜ (m : k)).add_mem_cancel_right hv2
    refine and_congr b (forall₂_congr fun t ht => ?_)
    rw [dotProduct_add, mul_add, AddChar.map_add_eq_mul, hv.2 t ht, mul_one]
  by_cases h : l ∈ coset P x m
  · simp only [schwartz, Set.indicator_of_mem h, Set.indicator_of_mem (mem.2 h), f, dotProduct_add, mul_add, neg_add,
      AddChar.map_add_eq_mul]
    ring
  · simp [schwartz, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt mem.1 h)]

include hG hm hb in
theorem fair_schwartz_diag {J : Type} (q : (J → k) ≃ₗ[k] (n → k)) {𝒰 : Set (Submodule k (J → k))} (h𝒰 : ∀ U ∈ 𝒰, U = ⊥) :
    IsThetaAdmissible 1 𝒰 fun z => schwartz (insert G.w₂ X.conn) x m (diag (q z)) := by
  have sw := (ArtinSoluble.Z.K.isSchwartz_schwartz (insert G.w₂ X.conn) x hm).2.2
  have o : schwartz (insert G.w₂ X.conn) x m (diag (0 : n → k)) = 0 := by
    rw [map_zero]; exact schwartz_origin X G hG x hb
  obtain ⟨χ, χ1, v, hv⟩ := schwartz_shift X G x hm hb
  have F : IsThetaAdmissible 1 (∅ : Set (Submodule k (n → k))) (schwartz (insert G.w₂ X.conn) x m ∘ diag) :=
    ⟨isTame sw.const sw.compact, o, fun _ h => h.elim, fun 𝒯 h _ => by
      rw [Set.subset_empty_iff.1 h, sInf_empty]
      exact kill (isTame sw.const sw.compact) χ1 fun y => by simpa using hv (diag y)⟩
  have F' := ArtinSoluble.L.Op.IsThetaAdmissible.comp F q
  refine ⟨F'.tame, F'.origin, fun U hU u hu => ?_, fun 𝒯 h hne => ?_⟩
  · rw [h𝒰 U hU, Submodule.mem_bot] at hu
    subst hu; exact F'.origin
  · have e : 𝒯 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun U hU =>
      hne (le_bot_iff.1 ((sInf_le hU).trans (h𝒰 U (h hU)).le))
    exact F'.kill 𝒯 (e ▸ Set.empty_subset _) hne

theorem isForm_posDef {J : Type} [Fintype J] (σ : k →+* ℂ) {H : Matrix J J ℂ} (h : H.PosDef) :
    IsForm σ (⊥ : Submodule k (J → k)) H := by
  refine ⟨h.posSemidef, fun z => ?_⟩
  have e : (σ ∘ ·) '' ((⊥ : Submodule k (J → k)) : Set (J → k)) = {0} := by
    rw [Submodule.bot_coe, Set.image_singleton, show σ ∘ (0 : J → k) = 0 from funext fun _ => σ.map_zero]
  rw [e, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot]
  refine ⟨fun hz => by_contra fun z0 => ?_, fun hz => by simp [hz, ArtinSoluble.Z.K.herm]⟩
  have := h.dotProduct_mulVec_pos (x := star z) (by simpa using z0)
  rw [star_star] at this
  exact this.ne' hz

end ArtinAllFieldsLemmas.GaussThetaIntegralAdditivity

open ArtinAllFieldsLemmas.GaussThetaIntegralAdditivity in
open scoped Classical in
theorem ArtinAllFieldsProofs.Z.X.headGaussLinE_holds : ArtinAllFieldsProofs.Z.X.HeadGaussLinE := by
  unfold ArtinAllFieldsProofs.Z.X.HeadGaussLinE
  intro p _ ι E _ _ ιE _ X hX n _ _ G hG H hH v m c x mm e hb
  cases isEmpty_or_nonempty n with
  | inl hn =>
    have : IsEmpty (Fin m) := ⟨fun j => G.Z_zero (Set.mem_of_subset_of_mem (hb j).2 (a := 0) fun i => hn.elim i).1⟩
    simp [ArtinSoluble.Z.K.gauss, ArtinSoluble.Z.K.gaussAt]
  | inr hn =>
  have card : Fintype.card X.Φ = 1 := by rw [Fintype.card_coe, hX.2.1, Finset.card_singleton]
  let σ₀ : X.Φ := ⟨ιE, by rw [hX.2.1]; exact Finset.mem_singleton_self _⟩
  have uniq : ∀ τ : X.Φ, τ = σ₀ := fun τ => Fintype.card_le_one_iff.1 card.le τ σ₀
  have : Nonempty (n × X.Φ) := ⟨(Classical.arbitrary n, σ₀)⟩
  have hk : Module.finrank ℚ E = 2 := by
    rw [ArtinSoluble.Z.K.Ad.finrank_eq X, hX.2.1, Finset.card_singleton]
  have hσ : ¬ ComplexEmbedding.IsReal ιE := fun hr => by
    have := X.type ιE
    rw [ComplexEmbedding.isReal_iff.1 hr] at this
    tauto
  let q : ((n × X.Φ) → E) ≃ₗ[E] (n → E) :=
    { toFun := fun z i => z (i, σ₀)
      invFun := fun y a => y a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => funext fun a => by rw [← uniq a.2]
      right_inv := fun y => rfl }
  have key : ∀ j, X.frac (schwartz (insert G.w₂ X.conn) (x j) (mm j)) (e j) =
      ArtinSoluble.L.Op.frac ιE (fun z => schwartz (insert G.w₂ X.conn) (x j) (mm j) (diag (q z)))
        (∏ a : n × X.Φ, MvPolynomial.X a ^ e j a.1 a.2)
        (∏ a : n × X.Φ, MvPolynomial.X a ^ e j a.1 (ComplexEmbedding.conjugate a.2.1)) := by
    intro j
    funext l u
    have emb_eq : ∀ z : (n × X.Φ) → E, ArtinSoluble.Z.K.emb X.Φ (q z) = ιE ∘ z := fun z => funext fun a => by
      show a.2.1 (z (a.1, σ₀)) = ιE (z a)
      rw [← uniq a.2]; exact congrArg (fun τ : X.Φ => τ.1 (z a)) (uniq a.2)
    simp only [ArtinSoluble.Z.K.CMTypeData.frac, ArtinSoluble.L.Op.frac, map_prod, map_pow, MvPolynomial.eval_X, Finset.prod_mul_distrib,
      Pi.star_apply, ← mul_assoc]
    congr 2
    by_cases hl : ∃ z : (n × X.Φ) → E, ιE ∘ z = l
    · obtain ⟨z, rfl⟩ := hl
      rw [ιE.injective.comp_left.extend_apply, ← emb_eq z, (ArtinSoluble.Z.K.Ad.emb_injective X).extend_apply]
      simp only [Function.comp_apply, ArtinSoluble.Z.K.Ad.co_eq, hX.2.2, inv_one, one_smul]
    · rw [Function.extend_apply' _ _ _ hl, Function.extend_apply' _ _ _ fun ⟨y, hy⟩ =>
        hl ⟨q.symm y, by rw [← emb_eq, q.apply_symm_apply, hy]⟩]
  simp only [key]
  exact ArtinSoluble.L.Op.gauss_sum hk hσ (U := fun _ => ⊥) (fun a => isForm_posDef ιE (hH.pos _))
    (fun j => fair_schwartz_diag X G hG (x j) (hb j).1 (hb j).2 q fun U ⟨_, hU⟩ => hU.symm) c _ _
