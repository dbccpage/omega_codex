import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WeightZeroHomomorphisms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity

noncomputable section
namespace ArtinSoluble.C.Mix.GaloisFormGerms
open Lines Filter Topology
open PadicHodge (Qp Γ)
open ArtinSoluble.C.Lev (decHom)
open Finsupp (linearCombination)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {L : LimitField p} {N N' : Subgroup (𝔾 p)} {σ : 𝔾 p} {c c' : 𝔾 p →₀ 𝕌 p}

theorem comb_congr {G R M : Type} [Semiring R] [AddCommMonoid M] [Module R M] {c : G →₀ R} {y y' : G → M}
    (h : ∀ g ∈ c.support, y g = y' g) : linearCombination R y c = linearCombination R y' c :=
  Finsupp.sum_congr fun g k => by simp only [h g k]

theorem exists_basis (L : LimitField p) (w : Place p) : ∃ (n : ℕ) (h : Fin n → ↥(w.D ⊓ L.toSubgroup) → ℤ_[p])
    (a : Fin n → ↥(w.D ⊓ L.toSubgroup) →₀ ℤ_[p]), (∀ j g k, h j (g * k) = h j g + h j k) ∧ (∀ j, IsCont ℤ_[p] (h j)) ∧
    ∀ (A M : Type) [CommRing A] [IsNoetherianRing A] [Algebra ℤ_[p] A] [AddCommGroup M] [Module A M] [Module ℤ_[p] M]
      [IsScalarTower ℤ_[p] A M] (y : _ → M), (∀ (r : ℤ_[p]) (x : M), r • x = 0 → r = 0 ∨ x = 0) → (∀ g k, y (g * k) = y g + y k) →
      IsCont A y → ∀ g, y g = ∑ j, h j g • linearCombination ℤ_[p] y (a j) := by
  have : CompactSpace ↥(w.D ⊓ L.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter L.isClosed).isCompact
  have r : (1 : MatRep L.toSubgroup Unit ℤ_[p]).IsRep ℤ_[p] .univ := ⟨PadicInt.p_nonunit, fun _ _ => IsCont.const (1 : ℤ_[p]), fun _ _ => rfl⟩
  obtain ⟨m, n, D, u, -, P, -⟩ := r.exists_presents_local w
  have one (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (g x) :
      ((1 : MatRep L.toSubgroup Unit ℤ_[p]).res (inf_le_right : w.D ⊓ L.toSubgroup ≤ _)).tensor M g x = x :=
    (Gal.ArtinFormalism.tensor_one _ _ _).trans (one_smul _ x)
  let U (g) : RowCoker D := Submodule.mkQ _ (u g ())
  have U1 (g k) : U (g * k) = U g + U k := by have := P.univ_mem.mul g k; rw [one] at this; exact congrFun this ()
  have U2 : IsCont ℤ_[p] U := P.univ_mem.cont.map (.proj ())
  have U3 : Function.Surjective (linearCombination ℤ_[p] U) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← P.span_univ]
    exact congrArg _ (Set.ext fun _ => ⟨fun ⟨g, h⟩ => ⟨g, (), h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩)
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := RowCoker D ⧸ Submodule.torsion ℤ_[p] (RowCoker D))
  let q := (Submodule.torsion ℤ_[p] (RowCoker D)).mkQ
  choose a ha using fun j => show ∃ a, q (linearCombination ℤ_[p] U a) = b j from (Submodule.mkQ_surjective _).comp U3 (b j)
  refine ⟨k, fun j g => b.coord j (q (U g)), a, by simp only [U1, map_add, implies_true], fun j => (U2.map q).map _, ?_⟩
  intro A M _ _ _ _ _ _ _ y tf ad ⟨V, fg, mem, ct⟩ g
  have rel (c) (hc : linearCombination ℤ_[p] U c = 0) : linearCombination ℤ_[p] y c = 0 := by
    have H (e : ℕ) : linearCombination ℤ_[p] y c ∈ Ring.jacobson A ^ e • V := by
      let π := (Ring.jacobson A ^ e • V).mkQ.restrictScalars ℤ_[p]
      have lc : IsLocallyConstant fun g (_ : Unit) => π (y g) := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
        (ct e g).mono fun _ h => funext fun _ => (Submodule.Quotient.eq _).2 h
      obtain ⟨f, -, hf⟩ := (P.represents _).surjOn (a := fun g (_ : Unit) => π (y g)) ⟨fun g k => by rw [one, ad, map_add]; rfl,
        ⟨_, Submodule.fg_span lc.range_finite, fun g => Submodule.subset_span ⟨g, rfl⟩, fun _ g =>
          (lc.eventually_eq g).mono fun _ h => sub_eq_zero.2 h ▸ zero_mem _⟩, by simp⟩
      refine (Submodule.Quotient.mk_eq_zero _).1 (?_ : π _ = 0)
      rw [Finsupp.apply_linearCombination, ← show f ∘ U = π ∘ y from funext fun g => congrFun₂ hf g (), ← Finsupp.apply_linearCombination, hc, map_zero]
    have := Module.Finite.iff_fg.2 fg
    exact congrArg Subtype.val ((Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := V) _ Ideal.jacobson_bot.ge).le
      (x := ⟨_, by simpa using H 0⟩) ((Submodule.mem_iInf _).2 fun e => (Submodule.mem_smul_top_iff _ _ _).2 (H e)))
  obtain ⟨r, hr⟩ := (Submodule.Quotient.mk_eq_zero _).1
    (show q (linearCombination ℤ_[p] U (.single g 1 - ∑ j, b.coord j (q (U g)) • a j)) = 0 by simp [ha])
  have := rel _ ((map_smul _ r.1 _).trans hr)
  rw [map_smul] at this
  simpa [sub_eq_zero] using (tf _ _ this).resolve_left (nonZeroDivisors.coe_ne_zero r)

theorem mem_D {g : 𝔾 p} : g ∈ (σ⁻¹ • B.place 1).D ↔ ∃ s, decAt B σ s = g := by
  rw [Place.mem_D_smul]
  exact ⟨fun h => (B.exists_dec 1 h).imp fun s e => by simp [decAt, e, mul_assoc],
    fun ⟨s, e⟩ => by simp [← e, decAt, mul_assoc, B.dec_mem_D]⟩

theorem dec_cont : Continuous (decAt B σ) := by unfold decAt; fun_prop

variable (B N σ) in
abbrev IsLocalContinuousHom (h : 𝔾 p → Qp p) : Prop := P.IsHom (N.comap (decHom B σ)) (h ∘ decAt B σ)

theorem isLocalContinuousHom_iff {h : 𝔾 p → Qp p} : IsLocalContinuousHom B L.toSubgroup σ h ↔ (∀ g k : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup), h (g * k).1 = h g + h k) ∧
    Continuous fun g : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) => h g := by
  have : CompactSpace (L.toSubgroup.comap (decHom B σ)) := P.PadicPeriodWeights.compactSpace (L.isOpen.preimage dec_cont)
  let e : L.toSubgroup.comap (decHom B σ) →* ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) :=
    ((decHom B σ).comp (Subgroup.subtype _)).codRestrict _ fun s => ⟨mem_D.2 ⟨s, rfl⟩, s.2⟩
  have c : Continuous e := ((dec_cont (B := B) (σ := σ)).comp continuous_subtype_val).subtype_mk _
  have s : Function.Surjective e := fun ⟨g, a, b⟩ => by obtain ⟨s, rfl⟩ := mem_D.1 a; exact ⟨⟨s, b⟩, rfl⟩
  rw [(c.isClosedMap.isQuotientMap c s).continuous_iff, s.forall₂]
  simp only [← map_mul]
  exact and_congr ⟨fun H a b => H a a.2 b b.2, fun H a ha b hb => H ⟨a, ha⟩ ⟨b, hb⟩⟩ continuousOn_iff_continuous_restrict

theorem isLocalContinuousHom_algebraMap {h : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) → ℤ_[p]} (a : ∀ g k, h (g * k) = h g + h k) (b : IsCont ℤ_[p] h) :
    IsLocalContinuousHom B L.toSubgroup σ fun g => algebraMap _ _ (h (inK _ g)) := by
  simp only [isLocalContinuousHom_iff, inK_coe, a, map_add, implies_true, true_and]
  exact P.continuous_of_isCont (b.map (Algebra.linearMap ℤ_[p] (Qp p)))

theorem emb_algebraMap_padicInt (a : ℤ_[p]) : emb (algebraMap _ (Qp p) a) = Z.ofZp p a := rfl

variable (B N σ c) in
structure Sen : Prop where
  mem : ∀ g ∈ c.support, g ∈ (σ⁻¹ • B.place 1).D ⊓ N
  wt : ∀ h, IsLocalContinuousHom B N σ h → Gal.val c (emb ∘ h) = emb (P.wtHom (h ∘ decAt B σ) 1)

variable (B L σ) in
theorem exists_sen : ∃ c, Sen B L.toSubgroup σ c := by
  classical
  obtain ⟨n, h, a, h1, h2, H⟩ := exists_basis L (σ⁻¹ • B.place 1)
  have o : IsOpen (L.toSubgroup.comap (decHom B σ) : Set (Γ p)) := L.isOpen.preimage dec_cont
  choose w hw using fun j => Exists.intro (p := P.HasWt _ 1) _ ((isLocalContinuousHom_algebraMap (h1 j) (h2 j)).hasWt o 1)
  obtain ⟨d, hd⟩ : ∃ d, d = ∑ j, emb (w j) • (a j).mapRange (Z.ofZp p) (map_zero _) := ⟨_, rfl⟩
  refine ⟨d.mapDomain Subtype.val, fun g hg => ?_, fun y hy => ?_⟩
  · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg); exact g.2
  obtain ⟨y1, y2⟩ := isLocalContinuousHom_iff.1 hy
  have : CompactSpace ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) := isCompact_iff_compactSpace.1 ((Place.isClosed_D _).inter L.isClosed).isCompact
  have y3 := P.isCont_cocycle (p := p) (c := fun g : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) => y g) 1 y1 fun φ =>
    (y2.mul_const (φ 1)).congr fun g => by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have e := H ℤ_[p] (Qp p) (fun g => y g) (fun r x k => (mul_eq_zero.1 ((Algebra.smul_def r x).symm.trans k)).imp_left (map_eq_zero_iff _ (padic_injective _)).1) y1 y3
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Qp p, ∀ j, linearCombination ℤ_[p] (fun g : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) => y g) (a j) = x j := ⟨_, fun _ => rfl⟩
  simp only [hx] at e
  have k := P.HasWt.sum .univ fun j => (hw j).const_mul (x j)
  rewrite [(k.congr (l' := y ∘ decAt B σ) ?_).wtHom_eq]
  · simp only [hd, ← hx, Gal.val, Finsupp.linearCombination_mapDomain, map_sum, map_smul, map_mul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp only [Finsupp.linearCombination_apply, map_finsuppSum, Algebra.smul_def (R := ℤ_[p]), map_mul, emb_algebraMap_padicInt, smul_eq_mul, Function.comp]
  · filter_upwards [o.mem_nhds (one_mem _)] with s hs
    have m : decAt B σ s ∈ (σ⁻¹ • B.place 1).D ⊓ L.toSubgroup := ⟨mem_D.2 ⟨s, rfl⟩, hs⟩
    exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [Function.comp, inK, dif_pos m, Algebra.smul_def, mul_comm]) (e ⟨_, m⟩).symm

theorem Sen.agree (s : Sen B L.toSubgroup σ c) (s' : Sen B L.toSubgroup σ c') {A M : Type} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module (𝕌 p) M] (j : ℤ_[p] →+* A) (hj : ∀ a (x : M), j a • x = Z.ofZp p a • x) {y : 𝔾 p → M}
    (y1 : ∀ g k : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup), y (g * k).1 = y g + y k)
    (y2 : IsCont A fun g : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup) => y g) : linearCombination (𝕌 p) y c = linearCombination (𝕌 p) y c' := by
  obtain ⟨n, h, a, h1, h2, H⟩ := exists_basis L (σ⁻¹ • B.place 1)
  obtain ⟨m, e⟩ : ∃ m : Fin n → M, ∀ g : ↥((σ⁻¹ • B.place 1).D ⊓ L.toSubgroup), y g = ∑ i, j (h i g) • m i := by
    let _ := j.toAlgebra
    let _ := Module.compHom M j
    have : IsScalarTower ℤ_[p] A M := .of_algebraMap_smul fun _ _ => rfl
    exact ⟨_, H A M (fun g => y g) (fun r x k => by simpa [map_eq_zero_iff _ (padic_injective _)] using (hj r x).symm.trans k) y1 y2⟩
  have k {c} (s : Sen B L.toSubgroup σ c) :
      linearCombination (𝕌 p) y c = ∑ i, Gal.val c (emb ∘ fun g => algebraMap _ (Qp p) (h i (inK _ g))) • m i := by
    simp only [Gal.val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [e ⟨g, s.mem g hg⟩, hj, Finset.smul_sum, smul_assoc, Function.comp, inK, dif_pos (s.mem g hg), emb_algebraMap_padicInt]
  simp only [k s, k s', s.wt _ (isLocalContinuousHom_algebraMap (h1 _) (h2 _)), s'.wt _ (isLocalContinuousHom_algebraMap (h1 _) (h2 _))]

theorem Sen.conj (s : Sen B N σ c) {k : 𝔾 p} (hk : ∀ g ∈ N, k * g * k⁻¹ ∈ N') :
    Sen B N' (σ * k⁻¹) (c.mapDomain fun g => k * g * k⁻¹) := by
  classical
  have e : decAt B (σ * k⁻¹) = (fun g => k * g * k⁻¹) ∘ decAt B σ := funext fun _ => by simp [decAt, mul_assoc]
  refine ⟨fun g hg => ?_, fun h H => ?_⟩
  · obtain ⟨g, m, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
    exact ⟨by simpa [mul_smul] using (s.mem g m).1, hk g (s.mem g m).2⟩
  have l : N.comap (decHom B σ) ≤ N'.comap (decHom B (σ * k⁻¹)) := fun x hx => show decAt B _ x ∈ N' from e ▸ hk _ hx
  rw [IsLocalContinuousHom, e] at H
  rw [Gal.val, Finsupp.linearCombination_mapDomain, e]
  exact s.wt (h ∘ fun g => k * g * k⁻¹) ⟨fun a ha b hb => H.1 a (l ha) b (l hb), H.2.mono l⟩

theorem Sen.mono (s : Sen B N σ c) (l : N ≤ N') : Sen B N' σ c :=
  ⟨fun g h => (s.mem g h).imp_right (@l g), fun h H => s.wt h ⟨fun a ha b hb => H.1 a (l ha) b (l hb), H.2.mono fun _ h => l h⟩⟩

theorem decAt_dec (s x : Γ p) : decAt B (B.dec 1 s * σ) x = decAt B σ (s⁻¹ * x * s) := by simp [decAt, mul_assoc]

theorem isLocalContinuousHom_dec_mul {h} (H : IsLocalContinuousHom B N σ h) (s : Γ p) : IsLocalContinuousHom B N (B.dec 1 s * σ) h := by
  have l (x) (hx : decAt B (B.dec 1 s * σ) x ∈ N) : decAt B σ (s⁻¹ * x * s) ∈ N := by rwa [← decAt_dec]
  simp only [IsLocalContinuousHom, Function.comp_def, decAt_dec]
  exact ⟨fun a ha b hb => by simpa [mul_assoc] using H.1 _ (l a ha) _ (l b hb), H.2.comp (f := fun x => s⁻¹ * x * s) (by fun_prop) l⟩

theorem isSen_iff {t : Typ B} {K : LimitField p} (fr : Frame t K) {M : Type} [Group M] (χ : K.toSubgroup →* M) (c : fr.Vec (𝕌 p)) :
    fr.IsSen χ c ↔ ∀ i, Sen B (χ.ker.map K.toSubgroup.subtype) (B.dec 1 (fr.s i) * fr.base i) (c i) := by
  have a (i) : (B.dec 1 (fr.s i) * fr.base i)⁻¹ • B.place 1 = fr.place i := by
    rw [mul_inv_rev, mul_smul, Place.mem_D.1 (inv_mem (B.dec_mem_D ..))]; rfl
  have b (σ) (N : Subgroup (𝔾 p)) : Subgroup.closure (decAt B σ ⁻¹' N) = N.comap (decHom B σ) := (N.comap (decHom B σ)).closure_eq
  have w (h : 𝔾 p → Qp p) (σ s) : P.wtHom (h ∘ decAt B (B.dec 1 s * σ)) 1 = P.wtHom (h ∘ decAt B σ) s := by
    simpa only [Function.comp_def, decAt_dec, one_mul] using P.wtHom_conj (l := h ∘ decAt B σ) (s := 1) s
  refine ⟨fun s i => ⟨a i ▸ s.mem i, fun h H => ?_⟩, fun s => ⟨fun i => a i ▸ (s i).mem, fun i h H => ?_⟩⟩
  · rw [w]; refine s.wt i h ?_
    rw [b]; simpa using isLocalContinuousHom_dec_mul H (fr.s i)⁻¹
  · rw [b] at H
    rw [← w]; exact (s i).wt h (isLocalContinuousHom_dec_mul H _)

end ArtinSoluble.C.Mix.GaloisFormGerms
