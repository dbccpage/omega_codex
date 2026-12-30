import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.TeichmullerFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.WeilGroupDensity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity
noncomputable section
open NumberField Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.WittRigidity
open CMTypeData.TowerAvatar
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X Y : CMTypeData k p} {n : Type} [Fintype n]
  {U : Set (n → Af k)} {F : (n → Af k) → ℂ_[p]} {x : n → Af k} {L : Submodule ℤ (n × X.Φ → ℂ)} {v : (Af k)ˣ} {s : ℂ_[p] ≃+* ℂ_[p]}

theorem smul_mem (h : X.IsTube U) (hv : ∀ w ∉ X.conn, v.1 w = 1) : v • x ∈ U ↔ x ∈ U := by
  have : v • x - x ∈ zeroAt X.connᶜ := fun i w hw => show v.1 w * x i w - x i w = 0 by rw [hv w hw, one_mul, sub_self]
  exact ⟨fun m => by simpa using h.add_mem m (neg_zeroAt this), fun m => by simpa using h.add_mem m this⟩

theorem smul_core (h : X.IsTube U) (hv : ∀ w ∉ X.conn, v.1 w = 1) : v • x ∈ X.core U ↔ x ∈ X.core U :=
  and_congr (smul_mem h hv) ⟨fun m => inv_smul_smul v x ▸ smul_zeroAt m v⁻¹.1, fun m => smul_zeroAt m v.1⟩

variable (X) in
theorem conj_iff (hs : ∀ x, ‖s x‖ = ‖x‖) {a b : ℕ} (hd : ∀ x, ‖x‖ ≤ 1 → ‖s x ^ p ^ b - x ^ p ^ a‖ < 1) :
    ∃ c : (Af k)ˣ, (∀ w ∉ X.conn, c.1 w = 1) ∧ ∀ v : (Af k)ˣ, (∀ w ∉ X.mixed, v.1 w = c.1 w) → ∀ {n : Type} [Fintype n] {U : Set (n → Af k)} (F),
      X.IsTube U → (X.IsLimit (X.core U) F ↔ X.IsLimit (X.core U) fun x => s.symm (F (v • x))) := by
  classical
  obtain ⟨c, hc⟩ := conj X hs hd
  obtain ⟨_, hc'⟩ := conj X (s := s.symm) (a := b) (b := a) (s.surjective.forall.2 (by simp [hs]))
    (s.surjective.forall.2 fun x l => by rw [s.symm_apply_apply, norm_sub_rev]; exact hd x (hs x ▸ l))
  have ie (w) : idem X.conn w = if w ∈ X.conn then 1 else 0 := rfl
  obtain ⟨d, e⟩ : ∃ d : (Af k)ˣ, ∀ w, d.1 w = 1 + idem X.conn w * (c.1 w - 1) := by
    have : idem X.conn * idem X.conn = idem X.conn := DFunLike.ext _ _ fun w => show idem X.conn w * idem X.conn w = _ by simp +contextual [ie]
    exact ⟨.mkOfMulEqOne (1 + idem X.conn * (c.1 - 1)) (1 + idem X.conn * (c⁻¹.1 - 1))
      (by linear_combination (c.1 - 1) * (c⁻¹.1 - 1) * this + idem X.conn * c.mul_inv), fun _ => rfl⟩
  have d1 (w) (hw : w ∉ X.conn) : d.1 w = 1 := by simp [e, ie, hw]
  refine ⟨d, d1, @fun v hv n _ U F h => ?_⟩
  have v1 (w) (hw : w ∉ X.conn) := (hv w (hw ·.1)).trans (d1 w hw)
  have key {G} (hG : X.IsLimit U G) : ∃ G', X.IsLimit U G' ∧ (∀ x ∈ U ∩ zeroAt X.conn, G' x = s (G x)) ∧ ∀ x ∈ X.core U, G' (v • x) = s (G x) := by
    obtain ⟨G', hG', q⟩ := hc h hG
    refine ⟨G', hG', fun x hx => (q x hx).1, fun x hx => ?_⟩
    have m : idem X.conn • x ∈ zeroAt (X.connᶜ ∪ X.mixed) := fun i w hw => show idem X.conn w * x i w = 0 from
      mul_eq_zero.2 (hw.imp (fun n => (ie w).trans (if_neg n)) (hx.2 i w))
    have := (q (x + -(idem X.conn • x)) ⟨h.add_mem hx.1 (neg_zeroAt fun i w hw => m i w (.inl hw)), fun i w hw =>
      show x i w + -(idem X.conn w * x i w) = 0 by simp [ie, hw]⟩).2 _ m
    rw [neg_add_cancel_right] at this
    refine Eq.trans (congrArg G' (funext fun i => DFunLike.ext _ _ fun w => ?_)) this
    show v.1 w * x i w = x i w + -(idem X.conn w * x i w) + c.1 w * (idem X.conn w * x i w)
    by_cases hw : w ∈ X.mixed
    · rw [hx.2 i w hw]; ring
    · rw [hv w hw, e]; ring
  constructor <;> intro hF <;> obtain ⟨F₁, h1, e1, -⟩ := of_core h hF
  · obtain ⟨G, hG, e2⟩ := hc' h h1
    obtain ⟨F₂, h2, e3, e4⟩ := key hG
    refine limit_mono hG inter_subset_left fun x hx => s.eq_symm_apply.2 ?_
    have m := (smul_core h v1).2 hx
    rw [← e4 x hx, e1 m, ← sub_eq_zero, ← norm_le_zero_iff]
    exact le_of_etale h ((lims h).sub_mem h2 h1) (fun x hx => by simp [e3 x hx, (e2 x hx).1]) _ m.1
  · obtain ⟨F₂, h2, -, e4⟩ := key h1
    refine limit_mono h2 inter_subset_left fun x hx => ?_
    obtain ⟨x, rfl⟩ := MulAction.surjective v x
    have hx := (smul_core h v1).1 hx
    simp [e4 x hx, ← e1 hx]

theorem exists_thetaFn (hL : tors L = X.M n) {H θ} (o : IsPol L H) (hθ : θ ∈ theta L H) :
    ∃ f ∈ X.normalisedThetaFunctions L H, ∀ x, ∀ᶠ y in fl X x, f x = normalisedValue H θ (emb X.Φ y) := by
  have ex (x : n → Af k) : ∃ c, ∀ᶠ y in fl X x, c = normalisedValue H θ (emb X.Φ y) := by
    obtain ⟨y₀, h₀⟩ := (cauchy hL x).exists
    obtain ⟨m, m0, hm⟩ := hL.ge ⟨y₀, rfl⟩
    obtain ⟨L', -, -, t, dv⟩ := exists_mul o.lat m0
    obtain ⟨y, a, b⟩ := (h₀.and (cauchy (t.trans hL) x)).exists
    refine ⟨normalisedValue H θ (emb X.Φ y), b.mono fun z hz => ?_⟩
    obtain ⟨l, hl, e⟩ := dv _ hz
    have := o.phase_eq_one (add_mem (nsmul_mem a m) hm) hl
    rw [← smul_add, ← map_add, sub_add_cancel, phase, herm_nsmul_left, ← herm_nsmul_right] at this
    rw [Good.N_period (f := normalisedValue H θ) o ⟨θ, hθ, rfl⟩ (nsmul_mem hl m), phase, this, one_mul, e, ← map_add, add_sub_cancel]
  choose f h using ex
  exact ⟨f, ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => (near (h x)).mono fun x' e =>
    let ⟨_, a, b⟩ := (e.and (h x')).exists; b.trans a.symm, θ, hθ, fun y => at_co (h (X.co y))⟩, h⟩

theorem tube_of (hL : tors L = X.M n) (c : Chart X.ι L) {P : Prop} (h : ∀ᶠ y in fl X x, (‖X.ι (normalisedValue c.H c.θ (emb X.Φ y))‖ = 1 ↔ P)) :
    x ∈ X.tube c ↔ P := by
  rw [ev_tube hL, ← eventually_const (f := fl X x) (p := P)]
  exact eventually_congr (h.mono fun y => (and_iff_right (hL.ge ⟨y, rfl⟩)).trans)

theorem transfer (hs : ∀ x, ‖s x‖ = ‖x‖) {σ : ℂ ≃+* ℂ} (hσ : ∀ z, Y.ι (σ z) = s (X.ι z)) (g : (n → Af k) → n → Af k)
    (T : ∀ L H, tors L = X.M n → IsPol L H → ∃ (m : ℕ) (L' : _) (H' : _), m ≠ 0 ∧ tors L' = Y.M n ∧ IsPol L' H' ∧
      ∀ f ∈ X.normalisedThetaFunctions L (m • H), (fun x => σ (f (g x))) ∈ Y.normalisedThetaFunctions L' H') :
    (∀ U, X.IsTube U → Y.IsTube (g ⁻¹' U)) ∧ ∀ U F, X.IsLimit U F → Y.IsLimit (g ⁻¹' U) fun x => s (F (g x)) := by
  suffices key : ∀ {L} (_ : tors L = X.M n) (c : Chart X.ι L) {G}, IsReg L c.gen G →
      Y.IsTube (g ⁻¹' X.tube c) ∧ Alg Y (g ⁻¹' X.tube c) fun x => s (ex X G (g x)) by
    refine ⟨fun U ⟨L, hL, c, e⟩ => e ▸ (key hL c (c.isAff.isReg_const 0)).1, fun U F h => lim_closed fun ε e => ?_⟩
    obtain ⟨L, hL, c, G, r, le, l⟩ := h ε e
    exact ⟨_, limit_mono (key hL c r).2.limit (preimage_mono le) (eqOn_refl _ _), fun x hx => by rw [← map_sub, hs]; exact l _ hx⟩
  intro L hL c G r
  obtain ⟨j, θ, hθ, q⟩ := (c.pol.isReg_iff c.int.1).1 r
  obtain ⟨m, L', H', m0, hL', o', T⟩ := T L ((j + 1) • c.H) hL (c.pol.nsmul j.succ_ne_zero)
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (j.le_succ.trans (Nat.le_mul_of_pos_left (j + 1) (Nat.pos_of_ne_zero m0)))
  have n0 : j + i ≠ 0 := e ▸ mul_ne_zero m0 j.succ_ne_zero
  rw [smul_smul, e] at T
  obtain ⟨f₀, t0, e0⟩ := exists_thetaFn hL (c.pol.nsmul n0) (pow_mem_theta c.int.1 (j + i))
  obtain ⟨f₁, t1, e1⟩ := exists_thetaFn hL (c.pol.nsmul n0) (θ := θ * c.θ ^ i) (by rw [add_smul]; exact mul_mem_theta hθ (pow_mem_theta c.int.1 i))
  obtain ⟨c0, η₀, m0, q0⟩ := T _ t0
  obtain ⟨c1, η₁, m1, q1⟩ := T _ t1
  dsimp only at q0 q1
  let d : Chart Y.ι L' := ⟨H', η₀, o', m0, by
    rw [hL']; rintro _ ⟨y, rfl⟩
    obtain ⟨z, e⟩ := (e0 (g (Y.co y))).exists
    rw [← q0, hσ, hs, e]; exact (c.int.pow _).2 _ (hL.ge ⟨z, rfl⟩)⟩
  have tb : g ⁻¹' X.tube c = Y.tube d := ext fun x => (tube_of hL c (P := ‖X.ι (f₀ (g x))‖ = 1) ((e0 (g x)).mono fun y e => by
    rw [e, normalisedValue_pow, map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) n0])).trans
    (tube_of hL' d (((c0.eventually_eq x).comap Y.co).mono fun y e => by rw [← q0, e, hσ, hs])).symm
  refine ⟨⟨L', hL', d, tb⟩, Reg.alg (c := d) (G := fun z => η₁ z / η₀ z) ⟨L', hL', H', o', _, m0, _, m1, fun z hz => ⟨hz, rfl⟩⟩ hL' tb.le fun x hx => ?_⟩
  obtain ⟨z, ⟨t, a⟩, b0, b1⟩ := ((Reg.ev ⟨L, hL, r⟩ hL (x := g x) hx).and ((e0 _).and (e1 _))).exists
  have t : c.θ _ ≠ 0 := c.tube_subset_gen t
  filter_upwards [(c0.eventually_eq x).comap Y.co, (c1.eventually_eq x).comap Y.co] with y a0 a1
  rw [← normalizedValue_div (H := H'), ← q0, ← q1, a0, a1, ← map_div₀, hσ, b0, b1, normalizedValue_div, a, q _ t, pow_add]
  simp only [Pi.mul_apply, Pi.pow_apply, mul_div_mul_right _ _ (pow_ne_zero i t)]

theorem normalisedThetaFunctions_smul {b b' : (Af k)ˣ} (e : v * b'⁻¹ = b⁻¹) {H f} (h : f ∈ CMTypeData.normalisedThetaFunctions { X with b := b } L H) :
    (fun x => f (v • x)) ∈ CMTypeData.normalisedThetaFunctions { X with b := b' } L H :=
  ⟨h.1.comp_continuous (continuous_const_smul v.1), h.2.imp fun θ h => ⟨h.1, fun y => Eq.trans (congrArg f (funext fun i =>
    show v.1 * (b'⁻¹.1 * algebraMap k _ (y i)) = b⁻¹.1 * algebraMap k _ (y i) by rw [← e, Units.val_mul, mul_assoc])) (h.2 y)⟩⟩

theorem same (X X' : CMTypeData k p) (hj : X'.j = X.j) (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (h : ∀ σ σ' : k →+* ℂ, (∀ x, X.j (σ' x) = s (X.j (σ x))) → (σ' ∈ X'.Φ ↔ σ ∈ X.Φ)) :
    ∃ b : (Af k)ˣ, ∀ b' : (Af k)ˣ, (∀ w ∉ X.mixed, b'.val w = b.val w) → X.Same { X' with b := b' } := by
  have B := Module.finBasis ℚ k
  obtain ⟨g, S, a, b, ag, hS, hs, hd⟩ := exists_weil s (range fun i : (k →+* ℂ) × _ => X.j (i.1 (B i.2)))
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ ≃+* ℂ, ∀ z, X.j (τ z) = g (X.j z) := ⟨(X.j.trans g.toRingEquiv).trans X.j.symm, by simp⟩
  have hι (z) : X'.ι (τ z) = S (X.ι z) := (congrArg (algebraMap _ ℂ_[p]) (hj ▸ hτ z : X'.j (τ z) = g (X.j z))).trans (hS _).symm
  have ty (σ : k →+* ℂ) : (τ : ℂ →+* ℂ).comp σ ∈ X'.Φ ↔ σ ∈ X.Φ := h _ _ fun x => (hτ _).trans (by
    have ag (i) := ag (X.j (σ (B i))) ⟨(σ, i), rfl⟩
    rw [← B.sum_repr x]; simp only [map_sum, map_rat_smul, ag])
  have sur : Function.Surjective fun σ : k →+* ℂ => (τ : ℂ →+* ℂ).comp σ := fun σ => ⟨(τ.symm : ℂ →+* ℂ).comp σ, by ext; simp⟩
  have ind (σ : k →+* ℂ) (w) : Induces X'.ι ((τ : ℂ →+* ℂ).comp σ) w ↔ Induces X.ι σ w := by simp [Induces, hι, hs]
  have cn : X'.conn = X.conn := ext fun w => sur.exists.trans (exists_congr fun σ => and_congr (ty σ) (ind σ w))
  have mx : X'.mixed = X.mixed := ext fun w => and_congr (Set.ext_iff.1 cn w) (sur.exists.trans (exists_congr fun σ => and_congr (ty σ).not (ind σ w)))
  obtain ⟨b₀, r1, r2⟩ := CMTypeData.reciprocity X X' τ ty
  obtain ⟨c, c1, hc⟩ := conj_iff X hs hd
  refine ⟨c⁻¹ * b₀, fun b' hb => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, v⁻¹ * b₀ = b' := ⟨b₀ * b'⁻¹, by group⟩
  let π (w : Pl k) : (Af k)ˣ →* (w.adicCompletion k)ˣ := Units.map ⟨⟨fun x => x w, rfl⟩, fun _ _ => rfl⟩
  have hv (w) (hw : w ∉ X.mixed) : v.1 w = c.1 w := by
    have : π w (v⁻¹ * b₀) = π w (c⁻¹ * b₀) := Units.ext (hb w hw)
    exact congrArg Units.val (by simpa using this : π w v = π w c)
  have v1 (w) (hw : w ∉ X.conn) := (hv w (hw ·.1)).trans (c1 w hw)
  have t1 (n : Type) [Fintype n] := transfer (X := X) (Y := { X' with b := v⁻¹ * b₀ }) (n := n) hs hι (v⁻¹ • ·) fun L H hL o =>
    let ⟨m, L', H', a, b, c, d⟩ := r1 n L H hL o
    ⟨m, L', H', a, b, c, fun f hf => normalisedThetaFunctions_smul (X := X') (v := v⁻¹) (by simp) (d f hf)⟩
  have t2 (n : Type) [Fintype n] := transfer (Y := X) (X := { X' with b := v⁻¹ * b₀ }) (n := n) (s := S.symm) (σ := τ.symm)
    (S.surjective.forall.2 (by simp [hs])) (fun z => by rw [S.eq_symm_apply, ← hι, τ.apply_symm_apply]; rfl) (v • ·) fun L H hL o =>
    let ⟨m, L', H', a, b, c, d⟩ := r2 n L H hL o
    ⟨m, L', H', a, b, c, fun f hf => d _ (normalisedThetaFunctions_smul (X := X') (v := v) (b := v⁻¹ * b₀) (b' := b₀) (by simp [mul_comm]) hf)⟩
  refine ⟨hj, cn, mx, fun n _ U => ⟨fun u => ?_, fun u => ?_⟩, fun n _ U R u => ext fun F => ?_⟩
  · exact (congrArg X.IsTube (ext fun x => smul_mem u fun w hw => v1 w (cn ▸ hw))).mp ((t2 n).1 U u)
  · exact (congrArg (CMTypeData.IsTube _) (ext fun x => (smul_mem (x := v⁻¹ • x) u v1).symm.trans (by rw [smul_inv_smul]))).mp ((t1 n).1 U u)
  show CMTypeData.IsLimit _ (U ∩ zeroAt X'.mixed) F ∧ (∀ x ∈ U ∩ zeroAt X'.conn, F x ∈ R) ↔ _
  rw [cn, mx]
  refine and_congr_left' (Iff.trans ⟨fun l => ?_, fun l => ?_⟩ (hc v hv F u).symm)
  · exact limit_mono ((t2 n).2 _ _ l) (fun x => (smul_core u v1).2) fun _ _ => rfl
  · exact limit_mono ((t1 n).2 _ _ l) (fun x hx => (smul_core u v1).1 (by rwa [smul_inv_smul])) fun _ _ => by simp

end ArtinSoluble.Z.K.WittRigidity
