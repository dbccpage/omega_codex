import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.FontaineRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.PolarParts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
open PadicHodge (Γ Qp algClosureTensorMap σB epsL)
open P (BdRScalarExtension toPadicComplex₂)
open P.Cris (BcrisScalarExtension)
open P.DeRhamPeriods₂
open ClassFieldsTheory.LA (Per Ch ev_open)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {χ η : K.fixingSubgroup →ₜ* (Qp p)ˣ} {n m : Emb p K → ℤ} {s : Γ p} {μ : Γ p → (Qp p)ˣ}

variable (χ n) in
structure IsCrysChar : Prop where
  period : HasPeriod χ
  wt : ∀ (s : Γ p) (σ : Emb p K), (∀ x : K, s x = σ x) → P.wt (ext1 χ) s = n σ

theorem wt_sub {μ'} (a : P.IsChar K.fixingSubgroup μ) (b : P.IsChar K.fixingSubgroup μ') : P.wt (μ / μ') s = P.wt μ s - P.wt μ' s := by
  rw [eq_sub_iff_add_eq, ← P.wt_mul K.fixingSubgroup_isOpen (char_div a b) b, div_mul_cancel]

theorem wt_of_per {φ} (h : Per φ) (c : P.IsChar K.fixingSubgroup μ) (e : ∀ g ∈ K.fixingSubgroup, s⁻¹ (μ g : Qp p) = φ g) : P.wt μ s = 0 := by
  obtain ⟨t, t0, h⟩ := h.inv
  refine (wt_zero_iff K.fixingSubgroup_isOpen c).2 ⟨PadicHodge.σC s t, by simpa, ?_⟩
  filter_upwards [h, ev_open K.fixingSubgroup_isOpen] with g h m
  rw [σC_tw, h, ← e g m, map_inv₀]; exact congrArg _ (mul_inv_cancel_left₀ ((map_ne_zero _).2 ((map_ne_zero _).2 (μ g).ne_zero)) _)

theorem period_div {k B G : Type} [Field k] [CommRing B] [Algebra k B] (τ : G → B →ₐ[k] B) {a b c : G → k} (e : ∀ g, b g * c g = a g) :
    (∃ w, IsUnit w ∧ ∀ g, a g • τ g w = w) → (∃ w, IsUnit w ∧ ∀ g, b g • τ g w = w) → ∃ w, IsUnit w ∧ ∀ g, c g • τ g w = w := by
  rintro ⟨x, u, h⟩ ⟨y, v, k⟩
  obtain ⟨z, rfl⟩ := v.dvd (a := x)
  exact ⟨z, isUnit_of_mul_isUnit_right u, fun g => v.mul_left_cancel (by rw [← h g, ← e, map_mul, ← smul_mul_smul_comm, k])⟩

theorem IsCrysChar.div (a : IsCrysChar χ n) (b : IsCrysChar η m) : IsCrysChar (χ / η) (n - m) :=
  ⟨period_div (fun g : K.fixingSubgroup => algClosureTensorMap (σB g.1)) (fun g => by rw [div_val, mul_div_cancel₀ _ (η g).ne_zero]) a.1 b.1, fun s σ h => by
    rw [Pi.sub_apply, Int.cast_sub, ← a.2 s σ h, ← b.2 s σ h, ← wt_sub (isChar χ) (isChar η)]
    exact P.wt_congr K.fixingSubgroup_isOpen fun g m => Units.ext (by simp [ext1_mem _ m, div_val])⟩

theorem HasType.zero (h : HasType χ 0) : IsCrysChar χ 0 := by
  have u (g : K.fixingSubgroup) (d : HasDeg g.1 0) : (χ g : Qp p) = 1 := by
    obtain ⟨u, n, e⟩ := exists_artin_eq d
    rw [← onUnits_eq χ e, onUnits_apply, h u ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 n)]; simp [Blk.mono]
  obtain ⟨W, w, e⟩ := unramified (K := K) (n := 1) ⟨⟨fun g => Matrix.diagonal fun _ => (χ g : Qp p), by simp⟩, by simp⟩
    (continuous_pi fun _ => Units.continuous_val.comp χ.continuous).matrix_diagonal fun g d => by simp [u g d]
  refine ⟨⟨W 0 0, by rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one] at w, fun g => by simpa using e g 0 0⟩, fun s _ _ => .trans ?_ Int.cast_zero.symm⟩
  exact wt_of_per (((ch_of_isChar (isChar χ)).gal s⁻¹).unr K.fixingSubgroup_isOpen fun g m d => by
    rw [ext1_mem _ m, u _ fun x h => by simpa using d x h, map_one]) (isChar χ) fun _ _ => rfl

attribute [local irreducible] PadicHodge.res WeilDeligneTheory.weilReciprocityMap in
variable (K) in
theorem lubinTate : ∃ (κ : Γ p → Qp p) (w : (BcrisScalarExtension p)ˣ), Ch K.fixingSubgroup κ ∧ (∀ g, κ g ∈ K) ∧ (∀ u : Kˣ, ‖(u : K)‖ = 1 → κ (art K u) = (u : K)) ∧
    (∀ g ∈ K.fixingSubgroup, algClosureTensorMap (σB g) w.val = κ g • w.val) ∧ (Per fun g => (epsL g * (κ g)⁻¹) ^ 2) ∧ ∀ δ : Γ p, (¬ ∀ x : K, δ x = x) → Per fun g => δ (κ g) := by
  obtain ⟨j, ⟨X⟩⟩ : ∃ j, Nonempty (ClassFieldTheory₃.Model K j) := ⟨_, ⟨ClassFieldTheory₃.model K⟩⟩
  obtain ⟨π, ψ, f, w, c, rc, -, -, e⟩ := LocalCoefficients.Gal.lt_char X.emb
  have rc (γ) (w : X.x.W) (a : w.1 = PadicHodge.res j γ) (b : w.1 ∈ WeilDeligneTheory.LocalInertiaGroup X.x.k X.x.P) : ψ γ = WeilDeligneTheory.weilReciprocityMap X.x w := by
    rw [rc γ w a, (WeilDeligneTheory.weil.ker X.x w w.2).1.2 b, zpow_zero, mul_one]
  refine ⟨fun g => X.e (ψ g), w, X.eq ▸ c, fun g => (X.E _).2, fun u h => ?_, fun g m => e g (X.eq.ge m), ClassFieldsTheory.LA.per_eps ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb c rc,
    fun δ h => ClassFieldsTheory.LA.per_tau ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb c rc δ fun k => h (X.E.surjective.forall.2 k)⟩
  obtain ⟨w, a, b⟩ := X.artin_eq_iff.1 (mk_art_eq_artin K u).symm
  rw [← b, ← rc _ w a]
  rw [a]
  exact ⟨((PadicHodge.trans p).ine _ j _ X.emb.1).2 fun x k => by simpa using hasDeg_artinMap (u := u) (n := 0) (by rw [h]; simp) x k, (X.eq.ge (art K u).2).2⟩

open Classical in
theorem exists_single (σ : Emb p K) : ∃ χ, HasType χ (Pi.single σ 1) ∧ IsCrysChar χ (Pi.single σ 1) := by
  obtain ⟨κ, w, c, mem, ty, per, one, zero⟩ := lubinTate K
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ p, ∀ x : K, δ x = σ x := (Blk.exists_weil_emb σ).elim fun _ h => ⟨_, h⟩
  have c := c.gal δ
  obtain ⟨χ, h⟩ : ∃ χ : K.fixingSubgroup →ₜ* (Qp p)ˣ, ∀ g, χ g = δ (κ g) :=
    let f := MonoidHom.toHomUnits (G := K.fixingSubgroup) ⟨⟨fun g => δ (κ g), c.one⟩, fun a b => c.mul a a.2 b b.2⟩
    ⟨⟨f, Continuous.of_coeHom_comp (f := f) c.cont.restrict⟩, fun _ => rfl⟩
  refine ⟨χ, fun u n => by simp [h, ty u n, hδ, Blk.mono, Pi.single_apply], ?_, fun s τ e => ?_⟩
  · exact period_div (fun g : K.fixingSubgroup => algClosureTensorMap (σB g.1)) (fun g => inv_mul_cancel₀ (χ g).ne_zero) ⟨1, isUnit_one, fun _ => by rw [map_one, one_smul]⟩
      ⟨_, w.isUnit.map (LocalCoefficients.Gal.dT δ), fun g => by rw [LocalCoefficients.Gal.tmap_dT_comm, per g g.2, LocalCoefficients.Gal.dT_smul_eq_semilinear, ← h, inv_smul_smul₀ (χ g).ne_zero]⟩
  have k : (∀ x : K, (s⁻¹ * δ) x = x) ↔ σ = τ := by simp only [AlgHom.ext_iff, ← e, ← hδ]; exact forall_congr' fun _ => s.symm_apply_eq
  by_cases q : σ = τ
  · have d := char_div P.PadicPeriodWeights.isChar_eps (isChar χ)
    have := wt_of_per (s := s) one (char_mul d d) fun g m => by
      simp only [Pi.mul_apply, Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val, map_mul, map_div₀, gal_ε, ext1_mem _ m, h]
      rw [show s⁻¹ (δ (κ g)) = κ g from k.2 q ⟨_, mem g⟩]; ring
    rw [P.wt_mul K.fixingSubgroup_isOpen d d, wt_sub P.PadicPeriodWeights.isChar_eps (isChar χ), P.wt_eps] at this
    rw [q, Pi.single_eq_same, Int.cast_one]; linear_combination -this / 2
  · rw [Pi.single_eq_of_ne' q, Int.cast_zero]
    exact wt_of_per (zero _ (k.not.2 q)) (isChar χ) fun g m => by rw [ext1_mem _ m, h]; rfl

theorem HasType.crys (h : HasType χ n) : IsCrysChar χ n := by
  classical
  let M : AddSubgroup (Emb p K → ℤ) := .ofSub {n | ∃ χ, HasType χ n ∧ IsCrysChar χ n} ⟨_, exists_single K.val⟩ fun _ ⟨_, a⟩ _ ⟨_, b⟩ => ⟨_, a.1.div b.1, a.2.div b.2⟩
  obtain ⟨η, a, b⟩ : n ∈ M := by
    rw [pi_eq_sum_univ' n]; exact M.sum_mem fun σ _ => M.zsmul_mem (exists_single σ) _
  exact (congrArg₂ IsCrysChar (div_div_cancel η χ) (sub_zero n)).mp (b.div (HasType.zero (sub_self n ▸ a.div h)))

theorem exists_pole_lift {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (hχ : P.IsChar H μ) {n : ℤ} (neg : n < 0) (hw : P.wt μ s = -n) :
    ∃ b c Ω, Pole H μ s n b c Ω ∧ ∃ z, (∀ s, cp s (b - z) ∈ Fil p 0) ∧ ∀ g ∈ H, (μ g : Qp p) • ga g z = z := by
  obtain ⟨x, Ω, i, ld, ne⟩ := exists_period ho hχ hw
  obtain ⟨Z, z0, z1⟩ : ∃ Z, (∀ g ∉ H, cp (s * g) Z = 0) ∧ ∀ g ∈ H, al (μ g : Qp p) * cp (s * g) Z = x := by
    obtain ⟨X, rfl⟩ : ∃ X, cp s X = x := ⟨1 ⊗ₜ PadicHodge.σD s⁻¹ x, by simp⟩
    obtain ⟨U, o, hU⟩ := ClassFieldsTheory.LA.ex_open ((ev_open ho).and (i.and (eventually_dd_component_eq_component_cob μ s X)))
    obtain ⟨ι, _, q, e, -, -, I⟩ := exists_induce (H := H) o (fun g hg => (hU g hg).1) s
    obtain ⟨z0, z1⟩ := I μ hχ (fun _ => X) _ rfl
    refine ⟨_, z0, fun g hg => ?_⟩
    obtain ⟨u, hu, _, -, -, e⟩ := z1 g hg
    rw [e, ← sub_eq_zero, ← component_coboundary, ← (hU u hu).2.2, (hU u hu).2.1]
  obtain ⟨b, hb, f⟩ := exists_mem_ee_component_sub_mem_fil Z
  obtain ⟨c, h⟩ := Pole.of_polar hχ z0 (fun g hg => by rw [z1 g hg, sub_self]; exact zero_mem _) neg ld ne hb f
  refine ⟨_, _, _, h, Z, fun s => by rw [map_sub]; exact f s, fun g m => component_ext ((mul_left_surjective s).forall.2 fun t => ?_)⟩
  rw [component_smul, component_galoisAction, mul_assoc]
  by_cases h : t ∈ H
  · exact ((μ t).isUnit.map al).mul_left_cancel (by rw [z1 t h, ← z1 _ (mul_mem h m), hχ.1 t h g m, Units.val_mul, map_mul, mul_assoc])
  · rw [z0 t h, z0 _ ((mul_mem_cancel_right m).not.2 h), mul_zero]

theorem exists_exps (p2 : p ≠ 2) {ν : Type} {χ : ν → K.fixingSubgroup →ₜ* (Qp p)ˣ} {i j : ν} (ty : HasType (χ i / χ j) n)
    (gen : ∀ a : ℤ, ((χ i / χ j) (art K (Blk.BlockBundleRank.P K)) : Qp p) ≠ p ^ a) (T : Finset (Emb p K)) (pos : ∀ σ ∈ T, 0 < n σ) :
    ∃ y : Option T → K.fixingSubgroup → Qp p, LinearIndependent (Qp p) y ∧
      ∀ l, y l ∈ (fund χ).ExponentialImage i j ∧ Continuous (y l) ∧ ∀ g h, y l (g * h) = χ i g * y l h + y l g * χ j h := by
  obtain ⟨F⟩ := Blk.nonempty_frame K p2
  have ho := K.fixingSubgroup_isOpen
  have hθ (g) : (χ i g : Qp p) = χ j g * (χ i / χ j) g := by rw [div_val, mul_div_cancel₀ _ (Units.ne_zero _)]
  generalize χ i / χ j = θ at *
  choose b c Ω P Z using fun σ : T => exists_pole_lift ho (isChar θ) (neg_neg_of_pos (pos σ σ.2)) ((ty.crys.wt _ _ (F.gal_pt σ)).trans (by simp))
  let y (l : Option T) := l.elim (fun g => ((ext1 θ g : (Qp p)ˣ) : Qp p) - 1) c
  refine ⟨fun l g => -(χ j g * y l g), Fintype.linearIndependent_iff.2 fun a h => ?_, fun l => ?_⟩
  · have h (g : K.fixingSubgroup) : ∑ l, a l * y l g = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← neg_mul, mul_left_comm (a _), ← Finset.mul_sum, Pi.zero_apply, mul_eq_zero, neg_eq_zero,
        Units.ne_zero, false_or] using congrFun h g
    simp only [Fintype.sum_option, y, Option.elim, ext1_coe] at h
    have z : ∀ σ, a (some σ) = 0 := funext_iff.1 <| not_not.1 fun ne => by
      obtain ⟨x, m, x0, e⟩ := hasBePeriod_iff_exists_coboundary_eq_zero.1 (poles_independent ho (isChar θ) (s := fun σ : T => Blk.gal (F.pt σ.1)) (fun σ τ m => Subtype.ext (AlgHom.ext fun x => by
        rw [← F.gal_pt, ← F.gal_pt]; exact ((Blk.gal (F.pt σ.1)).symm_apply_eq.1 (m x)).symm)) P (a := (a <| some ·)) ⟨-a none, fun g m => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofChar_apply, ext1_mem _ m]; linear_combination h ⟨g, m⟩⟩ ne).1
      obtain ⟨y, my, u⟩ := exists_inv_mem_ee_of_cob_eq_zero ho (isChar θ) (mem_ee_iff_mem_span_frobeniusInvariants.2 m) x0 e
      exact (of_period (χ := θ) F p2 (mem_ee_iff_mem_span_frobeniusInvariants.2 m) my u fun g => by have := e g g.2; rwa [cob_apply, ext1_coe, sub_eq_zero] at this).elim gen
    exact Option.rec (Or.resolve_right (by simpa [z, sub_eq_zero] using h _) (gen 0)) z
  obtain ⟨b, e, z, f, k⟩ : ∃ b, IsBeCoboundary K.fixingSubgroup (ext1 θ) b (y l) ∧ ∃ z, (∀ s, cp s (b - z) ∈ Fil p 0) ∧ ∀ g ∈ K.fixingSubgroup, (ext1 θ g : (Qp p)ˣ).val • ga g z = z := by
    obtain _ | σ := l
    · exact ⟨1, ⟨one_mem _, fun g _ s => by simp [y]⟩, 0, fun s => by simpa using (leadingTerm_zero_al (p := p) 1).mem, fun _ _ => by rw [map_zero, smul_zero]⟩
    · exact ⟨_, (P σ).ex, Z σ⟩
  obtain ⟨mul, cont⟩ := mem_cocycles_ofChar_iff.1 (e.z1 ho (isChar θ))
  refine ⟨⟨b, e.mem, z, f, fun g => ?_⟩, ((Units.continuous_val.comp (χ j).continuous).mul cont.restrict).neg, fun g h => ?_⟩
  · change (χ i g : Qp p) • ga g.1 z = (χ j g : Qp p) • z ∧ (χ j g : Qp p) • b - (χ i g : Qp p) • ga g.1 b = -(χ j g * y l g) • 1
    rw [hθ, ← ext1_coe θ]
    refine ⟨by rw [mul_smul, k g g.2], component_ext fun s => ?_⟩
    simp only [map_sub, component_smul, component_galoisAction, map_one, map_neg, map_mul, ← e.eq g g.2 s]; ring
  · simp only [Subgroup.coe_mul, mul g g.2 h h.2, hθ, ext1_coe, map_mul, Units.val_mul]; ring

end ArtinSoluble.L.Crys.CrystallineLifts
