import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.TensorPowerAction

open Filter Matrix Fintype
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations Classical MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Cx FG
namespace FG
theorem zq {l : ℕ} [Fact l.Prime] (a : ℕ) (x y : ℤ_[l]) : PadicInt.toZModPow a x = PadicInt.toZModPow a y ↔ (l : ℤ_[l]) ^ a ∣ x - y := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
theorem map_toZModPow_eq_of_le {l : ℕ} [Fact l.Prime] {a b : ℕ} (h : a ≤ b) {J : Type} {x y : Matrix J J ℤ_[l]} (e : x.map (PadicInt.toZModPow b) = y.map (PadicInt.toZModPow b)) :
    x.map (PadicInt.toZModPow a) = y.map (PadicInt.toZModPow a) := Matrix.ext fun i j =>
  (zq _ _ _).2 ((pow_dvd_pow _ h).trans ((zq _ _ _).1 (congrFun (congrFun e i) j)))
theorem quo {F E : Type} [Field F] [Field E] [Algebra F E] (L : IntermediateField F E) [FiniteDimensional F L] [Normal F L] :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (q : (E ≃ₐ[F] E) →* Q), Function.Surjective q ∧ ∀ τ τ', q τ = q τ' ↔ ∀ x ∈ L, τ x = τ' x :=
  ⟨_, inferInstance, inferInstance, (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) L).rangeRestrict, MonoidHom.rangeRestrict_surjective _, fun τ τ' => by
    simp only [Subtype.ext_iff, MonoidHom.coe_rangeRestrict, AlgEquiv.ext_iff, AlgEquiv.restrictNormalHom_apply, Subtype.forall]⟩
theorem alg {A G S : Type} [Group A] [Group G] [CommRing S] {g δ : ℕ} (D : A →* G) (r : G →* Mx g S) (χ : G →* S) {τ σ ρ} (d : σ = D τ * ρ) (w) (v : TensorCoordinates₂ g δ S) (m : ℕ) :
    χ σ ^ δ • sp δ (r σ⁻¹) (m • v) = χ (D w * ρ) ^ δ • sp δ (r (D w * ρ)⁻¹) (m • χ (D (τ * w⁻¹)) ^ δ • sp δ (r (D (w * τ⁻¹))) v) := by
  have a : χ (D w * ρ) * χ (D (τ * w⁻¹)) = χ σ := by rw [mul_comm, ← χ.map_mul, d]; congr 1; simp [mul_assoc]
  have b : (D w * ρ)⁻¹ * D (w * τ⁻¹) = σ⁻¹ := by simp [d, mul_assoc]
  rw [map_nsmul, map_nsmul, map_smul, ← Module.End.mul_apply, ← (sp δ).map_mul, ← r.map_mul, b, smul_comm m, smul_smul, ← mul_pow, a]
theorem mm {A G R S : Type} [Group A] [Group G] [CommRing R] [CommRing S] {g : ℕ} (D : A →* G) (r : G →* Mx g S) (f : R →+* S) (Γ : A → Mx g R)
    (h : ∀ τ, r (D τ) = (Γ τ).map f) (τ τ') : (Γ (τ * τ')).map f = (Γ τ * Γ τ').map f := by rw [Matrix.map_mul, ← h, ← h, ← h, map_mul, map_mul]
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
theorem uniq {N} (T : Tow Φ K N) {E : Type} [Field E] [CharZero E] (φ : T.S →+* E) {s s' : T.G} (h : ∀ f, φ (s.1 f) = φ (s'.1 f)) : s = s' :=
  mul_inv_eq_one.1 (Subtype.ext ((T.sep E φ).1 _ (s * s'⁻¹).2 fun f => (h _).trans (congrArg φ (s'.1.apply_symm_apply f))))
variable [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} [Fact l.Prime]
omit [Fact l.Prime] in
theorem nu (a : ℕ) : ∀ᶠ j in c.UU, a ≤ c.ν j := by
  filter_upwards [c.ν_eq, c.Q_top.eventually_ge_atTop (l ^ (2 * a))] with j h q
  have := c.CE.2.2.2
  have := (Nat.pow_le_pow_iff_right c.std.1.one_lt).1 ((q.trans (Nat.le_self_pow (by omega) _)).trans h.1)
  omega
omit [Fact l.Prime] in
theorem torsion_tensor_action_congr {j} {σ σ' : (c.X j).G} {v v' : TensorCoordinates₂ g δ (c.Zn j)} (h : (c.X j).χ σ ^ δ • sp δ ((c.X j).r σ⁻¹) v = (c.X j).χ σ' ^ δ • sp δ ((c.X j).r σ'⁻¹) v') (i) :
    trs i σ (tn v) = trs i σ' (tn v') := by
  simp only [trs, Cx.θ, Equiv.apply_symm_apply, tensor_power_action_apply]
  exact congrArg (fun w => (⟨1, ∑ α, single ((Uz δ).at _ α) (false, Fin.ofNat _ i) (tn w α)⟩ : c.AffineMapsAtLevel j)) h

theorem exists_sheetClassesAndTurns (π : c.Pt p) (z : Φ.T) (Γ : (ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]) →* Mx g ℤ_[l]) (D : ∀ j, (ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]) →* (c.X j).G)
    (H : ∀ᶠ j in c.UU, ∀ τ, (c.X j).r (D j τ) = (Γ τ).map (PadicInt.toZModPow (c.ν j)) ∧ ∀ f, τ (π.φ j f) = π.φ j ((D j τ).1 f))
    (e : TensorCoordinates₂ g δ ℤ) {ρ} (t : Fin ρ → _) (ind : LinearIndependent ℤ_[l] fun a => act (Γ (t a)) e) :
    ∃ ϱ ≥ ρ, Nonempty (GaloisSheetClassesAndTurns π (fun _ => tn fun t => (e t : _)) ϱ) := by
  obtain ⟨ϱ, le, h, ind, ν, hν⟩ := lat ((sp δ).comp Γ) (fun s => e s) t ind
  obtain ⟨j₀, ⟨H₀, n₀⟩, o₀⟩ := ((H.and (nu ν)).and π.ok).exists
  obtain ⟨L, fd, nm, hL⟩ := fld (F := π.Kx) (c.X j₀) (π.φ j₀) fun f m =>
    ⟨⟨_, IntermediateField.subset_adjoin _ _ ⟨⟨f, m⟩, rfl⟩⟩, (RingHom.congr_fun o₀.1 ⟨f, m⟩).symm⟩
  have one : ∀ a, (1 : Mx g ℤ_[l]).map (PadicInt.toZModPow a) = 1 := fun a => Matrix.map_one _ (map_zero _) (map_one _)
  replace hL : ∀ τ, (∀ x ∈ L, τ x = x) ↔ (Γ τ).map (PadicInt.toZModPow (c.ν j₀)) = (1 : Mx g ℤ_[l]).map (PadicInt.toZModPow _) :=
    fun τ => by rw [hL τ _ (H₀ τ).2, (H₀ τ).1, one]
  obtain ⟨Q, _, _, q, su, hq⟩ := quo L
  let P := fun j => ∀ τ, D j τ = 1 → q τ = 1
  have hP : ∀ᶠ j in c.UU, P j := by
    filter_upwards [H, nu (c.ν j₀)] with j a b τ d
    exact ((hq τ 1).2 ((hL τ).2 (map_toZModPow_eq_of_le b (by rw [← (a τ).1, d, map_one, one])))).trans (map_one q)
  choose! rep cl h1 h2 h3 h4 using fun j (u : P j) => cls (D j) q su u
  have E := equivFin Q
  choose T hT using fun a => su (E.symm a)
  have key : ∀ᶠ j in c.UU, ∀ τ (σ σ' : (c.X j).G), σ = D j τ * σ' ↔ ∀ f, π.φ j (σ.1 f) = τ (π.φ j (σ'.1 f)) := H.mono fun j a τ σ σ' =>
    ⟨fun b f => by rw [b, (a τ).2]; rfl, fun b => uniq _ (π.φ j) fun f => by rw [b, (a τ).2]; rfl⟩
  refine ⟨ϱ, le, ⟨{
    Γ := fun a => tn (act (Γ (h a)) e)
    ind := LinearIndependent.of_comp (LinearMap.funLeft ℤ_[l] ℤ_[l] ix) (by convert ind using 2 with a; exact funext (tensor_apply_index _))
    rep := rep
    L := L
    ok := ⟨fd, nm, ?_⟩
    m := _
    τ := T
    cl := fun j σ => E (cl j σ)
    d := fun j a => D j (T a)
    s := fun a => E.permCongr (Equiv.mulLeft (a.elim 1 fun a => q (h a)))
    cls := ?_
    vec := ?_ }⟩⟩
  · filter_upwards [hP, key] with j u y
    exact ⟨fun σ σ' => (h1 j u σ σ').trans (exists_congr fun τ => y τ σ σ'), h2 j u, fun τ b =>
      (hq τ 1).1 ((u τ (by simpa using ((y τ 1 1).2 fun f => (b f).symm).symm)).trans (map_one q).symm)⟩
  · filter_upwards [hP, key] with j u y a
    simp only [E.apply_eq_iff_eq_symm_apply]
    exact ⟨h4 j u _, fun σ => (h3 j u σ _).trans (exists_congr fun τ => and_congr (by rw [← hT, hq]) (y τ σ _))⟩
  · filter_upwards [hP, H, nu 1] with j u y n1 σ a
    obtain ⟨τ, b, d⟩ := (h3 j u σ _).1 rfl
    generalize hw : T (E.permCongr (Equiv.mulLeft ((some a).elim 1 fun a => q (h a))) (E (cl j σ))) = w
    have qw : q ((h a)⁻¹ * (w * τ⁻¹)) = q 1 := by simp [← hw, hT, b]
    obtain ⟨α, hα⟩ := hν a ((h a)⁻¹ * (w * τ⁻¹)) ((((c.X j).χ (D j (τ * w⁻¹))).val : ℤ_[l]) ^ δ) (fun x => (zq _ _ _).1 (by
      rw [MonoidHom.comp_apply, map_tensorPowerAction, map_toZModPow_eq_of_le n₀ ((hL _).1 ((hq _ _).1 qw)), ← map_tensorPowerAction, map_one]; rfl))
      (Dvd.dvd.trans (by simpa using map_dvd (Int.castRingHom ℤ_[l]) (chi c.std.1 (Nat.one_le_iff_ne_zero.1 n1) (c.X j) z c.std.2.2.2.1 (D j (τ * w⁻¹)))) (sub_one_dvd_pow_sub_one _ _))
    refine ⟨α, fun i m => ?_⟩
    rw [mul_inv_cancel_left] at hα
    have := torsion_tensor_action_congr (alg (D j) (c.X j).r (c.X j).χ d w (fun s => (e s : c.Zn j)) m) i
    convert this using 1 <;> refine congrArg _ (funext fun x => ?_) <;> obtain ⟨s, rfl⟩ := tensorIndex_bijective.2 x <;> simp only [tensor_apply_index, Pi.smul_apply]
    have := congrArg (fun v => PadicInt.toZModPow (c.ν j) (v s)) hα
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, MonoidHom.comp_apply] at this
    refine congrArg _ (this.symm.trans ?_)
    rw [map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val, map_tensorPowerAction, (y _).1]
    simp
end FG

theorem sheetTurnsStatement_holds : SheetTurnsStatement := fun vx K₀ n g Φ K _ A l k δ Ax _ _ c p _ s _ io z x e ρ γ ⟨hz, hf, hp, _, hφ⟩ hγ ind => by
  generalize s.π = π at *
  obtain ⟨-, fam, le, hee, -⟩ := c.std
  obtain ⟨-, -, -, φ₀, h0, hK, -⟩ := vx K₀ n g l Φ K fam le inferInstance hee p io z x hz hf hp
  obtain ⟨j₀, a, b⟩ := (π.ok.and hφ).exists
  have e0 : π.φ₀ = φ₀ := RingHom.ext fun f => by rw [← a.1, (h0 f).2.1]; exact b _
  have G := torsionTower_galois_holds K₀ n g l Φ K fam le inferInstance hee p io z x hz hf hp.1 hp.2.1
  simp only [Raw.Gal, Set.mem_setOf_eq] at hγ
  rw [show Φ.Kx io K z x = π.Kx by rw [← hK, ← e0]; rfl] at G hγ
  choose Γ u D h1 h2 using G
  choose t ht using hγ
  have : ∀ j, ∃ D' : (ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]) →* (c.X j).G, (∀ f, π.φ j f = Φ.val io z x (ext Φ f)) →
      ∀ τ, (c.X j).r (D' τ) = (Γ τ).map (PadicInt.toZModPow (c.ν j)) ∧ ∀ f, τ (π.φ j f) = π.φ j ((D' τ).1 f) := fun j => by
    by_cases q : ∀ f, π.φ j f = Φ.val io z x (ext Φ f)
    · have w : ∀ (τ : ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]) f, τ (π.φ j f) = π.φ j ((D τ _ (c.X j)).1 f) := fun τ f => by rw [q, q]; exact h2 τ _ _ f
      exact ⟨.mk' (fun τ => D τ _ (c.X j)) fun τ τ' => uniq _ (π.φ j) fun f => by
        rw [← w, AlgEquiv.mul_apply, w τ', w]; rfl, fun _ τ => ⟨h1 τ _ _, w τ⟩⟩
    · exact ⟨1, fun h => (q h).elim⟩
  choose D' hD using this
  have H := hφ.mono hD
  have ex : ∀ {x y : Mx g ℤ_[l]}, (∀ᶠ j in c.UU, x.map (PadicInt.toZModPow (c.ν j)) = y.map (PadicInt.toZModPow (c.ν j))) → x = y := fun h =>
    Matrix.ext fun i i' => PadicInt.ext_of_toZModPow.1 fun a => by
      obtain ⟨_, b, d⟩ := (h.and (nu (c := c) a)).exists
      simpa only [Matrix.map_apply] using congrFun (congrFun (map_toZModPow_eq_of_le d b) i) i'
  refine exists_sheetClassesAndTurns π ⟨z, hz⟩ ⟨⟨Γ, ex (H.mono fun j h => ?_)⟩, fun τ τ' => ex (H.mono fun j h => ?_)⟩ D' H e t ?_
  · rw [← (h 1).1, map_one, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  · exact mm (D' j) (c.X j).r _ Γ (fun τ => (h τ).1) τ τ'
  · convert ind using 3 with a
    exact ((u _ _).1 (ht a)).symm

end TranscendenceDegreeOne.E
