import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
variable {p : ℕ} [hp : Fact p.Prime] {H U : Subgroup (Γ p)} {χ ν : Γ p → (Qp p)ˣ} {s g : Γ p} {φ h : Γ p → Qp p}

def cj (s g : Γ p) : Γ p := s * g * s⁻¹
theorem conj_map_mul₂ (s g k : Γ p) : cj s (g * k) = cj s g * cj s k := by unfold cj; group
theorem conj_mul_left (s k g : Γ p) : cj (s * k) g = cj s (cj k g) := by unfold cj; group
@[simp] theorem conj_one_left (g : Γ p) : cj 1 g = g := by unfold cj; group
theorem continuous_galois_conj (s : Γ p) : Continuous (cj s) := by unfold cj; fun_prop
theorem eventually_conj_nhds_one (s : Γ p) {P : Γ p → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∀ᶠ g in 𝓝 1, P (cj s g) :=
  ((continuous_galois_conj s).tendsto' 1 1 (by simp [cj])).eventually h

def lε (g : Γ p) : Qp p := logOf epsL g
theorem isHom_lε : IsHom (⊤ : Subgroup (Γ p)) lε := isHom_log isChar_eps isOpen_univ
theorem lε_mul (g k : Γ p) : lε (g * k) = lε g + lε k := isHom_lε.1 g trivial k trivial
theorem logCyclotomic_conj (s g : Γ p) : lε (cj s g) = lε g := by rw [cj, lε_mul, add_comm, ← lε_mul, inv_mul_cancel_left]
@[simp] theorem gal_lε (s g : Γ p) : s (lε g) = lε g := gal_logEps s g
theorem logEps_smul (g : Γ p) (a : Qp p) : logEps g • a = lε g * a := by rw [Algebra.smul_def, logEps_eq, lε]
theorem ε_mul (g k : Γ p) : epsL (g * k) = epsL g * epsL k := (isChar_eps (H := ⊤)).1 g trivial k trivial
theorem cyclotomic_conj₂ (s g : Γ p) : epsL (cj s g) = epsL g := by rw [cj, ε_mul, mul_comm, ← ε_mul, inv_mul_cancel_left]
@[simp] theorem gal_ε (s g : Γ p) : s (epsL g : Qp p) = epsL g := s.commutes (chi g : ℚ_[p])

theorem char_one (h : IsChar H χ) : χ 1 = 1 := map_one (hom h)
theorem ch_of_isChar (h : IsChar H χ) : Ch H fun g => χ g :=
  ⟨congrArg Units.val (char_one h), fun a ha b hb => by simp [h.1 a ha b hb], h.2⟩
theorem char_mono (h : IsChar H χ) (l : U ≤ H) : IsChar U χ := ⟨fun a ha b hb => h.1 a (l ha) b (l hb), h.2.mono l⟩
theorem char_triv : IsChar H 1 := ⟨by simp, continuousOn_const (c := 1)⟩
theorem char_mul (h : IsChar H χ) (k : IsChar H ν) : IsChar H (χ * ν) :=
  ⟨fun a ha b hb => by simp only [Pi.mul_apply, h.1 a ha b hb, k.1 a ha b hb, mul_mul_mul_comm], h.2.mul k.2⟩
theorem char_zpow (h : IsChar H χ) (n : ℤ) : IsChar H (χ ^ n) :=
  ⟨fun a ha b hb => by simp only [Pi.pow_apply, h.1 a ha b hb, mul_zpow],
    (h.2.zpow₀ n fun _ _ => .inl (Units.ne_zero _)).congr fun g _ => by simp⟩
theorem char_inv (h : IsChar H χ) : IsChar H χ⁻¹ := by simpa using char_zpow h (-1)
theorem char_div (h : IsChar H χ) (k : IsChar H ν) : IsChar H (χ / ν) := div_eq_mul_inv χ ν ▸ char_mul h (char_inv k)
theorem char_conj_eq (h : IsChar H χ) (hs : s ∈ H) (hg : g ∈ H) : χ (cj s g) = χ g := by
  rw [cj, h.1 _ (mul_mem hs hg) _ (inv_mem hs), mul_comm, ← h.1 _ (inv_mem hs) _ (mul_mem hs hg), inv_mul_cancel_left]
theorem wt_epsL_div (ho : IsOpen (H : Set (Γ p))) (h : IsChar H χ) : wt (epsL / χ) s = 1 - wt χ s := by
  rw [div_eq_mul_inv, wt_mul ho isChar_eps (char_inv h), wt_inv ho h, wt_eps, sub_eq_add_neg]

theorem ofChar_apply (g : Γ p) (a : Qp p) : ofChar χ g a = χ g * a := rfl

theorem mem_cocycles_ofChar_iff : h ∈ Z1 H (ofChar χ) ↔ (∀ a ∈ H, ∀ b ∈ H, h (a * b) = h a + χ a * h b) ∧ ContinuousOn h H :=
  and_congr_right fun _ => ⟨fun c => c .id, fun c φ => (c.mul (continuousOn_const (c := φ 1))).congr fun g _ => by
    simpa using φ.map_smul (h g) 1⟩

structure ContinuousOnInFiniteExtension {T : Type} [TopologicalSpace T] (S : Set T) (f : T → Qp p) : Prop where
  cont : ContinuousOn f S
  fix : ∀ᶠ u : Γ p in 𝓝 1, ∀ g ∈ S, u (f g) = f g

theorem ContinuousOnInFiniteExtension.mono {S S' : Set (Γ p)} (h : ContinuousOnInFiniteExtension S φ) (l : S' ⊆ S) : ContinuousOnInFiniteExtension S' φ :=
  ⟨h.1.mono l, h.2.mono fun _ e g hg => e g (l hg)⟩
theorem continuousOnInFiniteExtension_char (ho : IsOpen (H : Set (Γ p))) (h : IsChar H χ) : ContinuousOnInFiniteExtension H fun g => (χ g : Qp p) := ⟨h.2, (ch_of_isChar h).fix ho⟩
theorem continuousOnInFiniteExtension_logCyclotomic {S : Set (Γ p)} : ContinuousOnInFiniteExtension S lε := ⟨isHom_lε.2.mono fun _ _ => trivial, by simp⟩

theorem continuousOnInFiniteExtension_cocycle (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (hh : h ∈ Z1 H (ofChar χ)) : ContinuousOnInFiniteExtension H h := by
  obtain ⟨m, c⟩ := mem_cocycles_ofChar_iff.1 hh
  let ρ : LRep p 2 := fun g => .mkOfDetNeZero !![χ g, h g; 0, 1] (by simp)
  have e : ∀ g, (ρ g).val = !![(χ g : Qp p), h g; 0, 1] := fun _ => rfl
  obtain ⟨U, o, f⟩ := PadicHodge.W.fix_fld (H := H) (ρ := ρ) ⟨ho, fun a ha b hb => Units.ext (by
    simp [e, m a ha b hb, hχ.1 a ha b hb, add_comm]), continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    fin_cases i <;> fin_cases j
    exacts [hχ.2, c, continuousOn_const (c := 0), continuousOn_const (c := 1)]⟩
  exact ⟨c, (ev_open o).mono fun u hu g hg => congrFun₂ (f u hu g hg) 0 1⟩

theorem ev_nr (ho : IsOpen (H : Set (Γ p))) (c : Ch H φ) : ∀ᶠ g in 𝓝 1, Nr (toPadicComplex₂ (φ g)) :=
  (tend_nr (c.tend ho) (Log.norm_p_pos (p := p))).mono fun _ => nr_iff.2

theorem per_iff (ho : IsOpen (H : Set (Γ p))) (c : Ch H φ) :
    (∃ t ≠ 0, ∀ᶠ g in 𝓝 1, σC g t = toPadicComplex₂ (φ g) * t) ↔ Cob fun g => toPadicComplex₂ (padicLogarithm (φ g)) := by
  refine ⟨fun h => (Per.cob h).congr ((ev_nr ho c).mono fun g nr => (toCp_padicLog_eq_lg nr).symm), fun ⟨β, h⟩ => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, ‖β - toPadicComplex₂ b‖ < _ := approx β (ClassFieldsTheory.LA.p_pos (p := p))
  obtain ⟨t, nr, ht⟩ := exists_padicLog_eq₂ hb
  refine ⟨t, nr.ne, ?_⟩
  filter_upwards [h, ev_fix b, ev_nr ho c] with g e1 e2 e3
  refine eq_of_padicLog_eq₂ (nr.σ g) (e3.mul nr) ?_
  rw [ClassFieldsTheory.LA.padicLog_mul₃ e3 nr, ← sigmaC_lg_eq_lg_sigmaC nr, ← toCp_padicLog_eq_lg e3, e1, ht, map_sub, galois_toCp_comm, e2]; ring

theorem galois_padicComplex_conj (s g : Γ p) (x : ℂ_[p]) : σC (cj s g) (σC s x) = σC s (σC g x) := by
  rw [← σC_mul, ← σC_mul, cj, inv_mul_cancel_right]
theorem σC_surj (s : Γ p) : Function.Surjective (σC s) := fun x => ⟨σC s⁻¹ x, by rw [← σC_mul, mul_inv_cancel, σC_one]⟩
theorem σC_tw (s g : Γ p) (a : Qp p) (x : ℂ_[p]) : toPadicComplex₂ a * σC (cj s g) (σC s x) = σC s (toPadicComplex₂ (s⁻¹ a) * σC g x) := by
  rw [galois_padicComplex_conj, map_mul, galois_toCp_comm, show s (s⁻¹ a) = a from s.apply_symm_apply a]

theorem wt_zero_iff (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) :
    wt χ s = 0 ↔ ∃ Ω ≠ 0, ∀ᶠ g in 𝓝 1, toPadicComplex₂ (χ g : Qp p) * σC (cj s g) Ω = Ω := by
  have e : ∀ᶠ g in 𝓝 1, toPadicComplex₂ (s⁻¹ (logOf χ g) - logOf epsL g * s⁻¹ 0) = toPadicComplex₂ (padicLogarithm (s⁻¹ (χ g))) :=
    (ev_open ho).mono fun g hg => by rw [map_zero, mul_zero, sub_zero, padicLogarithm_galois (norm_eq hχ ho hg)]
  have : wt χ s = 0 ↔ Cob fun g => toPadicComplex₂ (padicLogarithm (s⁻¹ (χ g))) :=
    ⟨fun h => (hasWt_iff.1 (h ▸ hχ.hasWt ho s)).congr e, fun h => (hasWt_iff.2 (h.congr (e.mono fun _ => .symm))).wt_eq⟩
  rw [this, ← per_iff ho ((ch_of_isChar hχ).gal s⁻¹), iff_comm, ((σC_surj s).comp inv_surjective).exists]
  simp only [Function.comp_apply, σC_tw, (σC s).injective.eq_iff, ne_eq, map_eq_zero, inv_eq_zero]
  refine exists_congr fun t => and_congr_right fun t0 => eventually_congr (.of_forall fun g => ?_)
  rw [map_inv₀, ← div_eq_mul_inv, ← one_div t, div_eq_div_iff (by simpa) t0, one_mul, eq_comm]

theorem exists_alg {c : ℂ_[p]} (h : ∀ᶠ g in 𝓝 1, σC (cj s g) c = c) : ∃ a, toPadicComplex₂ a = c :=
  exists_toCp_eq_of_eventually_fixed ((eventually_conj_nhds_one s⁻¹ h).mono fun g => by rw [← conj_mul_left, mul_inv_cancel, conj_one_left]; exact id)

theorem hasWeight_iff_eventually_conj_coboundary {a : Qp p} : HasWt φ s a ↔ ∃ β, ∀ᶠ g in 𝓝 1, toPadicComplex₂ (φ g - lε g * a) = σC (cj s g) β - β := by
  rw [(σC_surj s).exists]
  refine exists_congr fun t => eventually_congr (.of_forall fun g => ?_)
  rw [galois_padicComplex_conj, ← (σC s).injective.eq_iff, σC_coe, map_sub (σC s), logEps_smul,
    show ∀ a, s (s⁻¹ a) = a from s.apply_symm_apply]; rfl

open PhiModuleTheory.T PhiModuleTheory.T.CyclotomicGenerator in
theorem h1_cyc (oU : IsOpen (U : Set (Γ p))) (ch : Ch U φ) (one : ∀ g ∈ U, φ g = 1 ↔ lε g = 0) {w : Γ p → ℂ_[p]}
    (hc : ContinuousOn w U) (hw : ∀ g ∈ U, ∀ h ∈ U, w (g * h) = w g + toPadicComplex₂ (φ g) * σC g (w h)) :
    ∃ u, ∀ᶠ g in 𝓝 1, w g = toPadicComplex₂ (φ g) * σC g u - u := by
  have A := isSemilinearAction_padicComplex p
  obtain ⟨C, C1, hC⟩ := normalisedTracesExist_holds p
  obtain ⟨c, c0, cC⟩ := exists_pos_mul_lt one_pos C
  obtain ⟨H, ho, hH⟩ := ex_open ((ev_open oU).and ((ch.fix oU).and ((tend_nr (ch.tend oU) c0).and eventually_near_one_padicCyclotomicChar)))
  have lU : H ≤ U := fun g hg => (hH g hg).1
  have le : CyclotomicKernelSubgroup₃ H ≤ H := (cyclotomicKernelSubgroup_le_level H 0).trans (Hmm_le H 0)
  have o : ∀ h ∈ CyclotomicKernelSubgroup₃ H, φ h = 1 := fun h hh => (one h (lU (le hh))).2 (by simp [lε, logOf, CharacterPowerDensity.cyclotomicCharacter_eq_one_of_mem_kernel hh])
  have fφ : ∀ k ∈ H, ∀ g ∈ H, σC g (toPadicComplex₂ (φ k)) = toPadicComplex₂ (φ k) := fun k hk g hg => by rw [galois_toCp_comm, (hH g hg).2.1 k (lU hk)]
  let v u g := w g - (toPadicComplex₂ (φ g) * σC g u - u)
  have vm : ∀ u, ∀ g ∈ H, ∀ h ∈ H, v u (g * h) = v u g + toPadicComplex₂ (φ g) * σC g (v u h) := fun u g hg h hh => by
    simp only [v, hw g (lU hg) h (lU hh), ch.mul g (lU hg) h (lU hh), map_sub, map_mul, σC_mul, fφ h hh g hg]; ring
  obtain ⟨b, hb⟩ := additive_H1_of_almostEtaleDescent p (ts1 p) ℂ_[p] σC H w A ho (hc.mono (le.trans lU)) fun g hg h hh => by
    rw [hw g (lU (le hg)) h (lU (le hh)), o g hg, map_one, one_mul]
  have vb : ∀ h ∈ CyclotomicKernelSubgroup₃ H, v b h = 0 := fun h hh => by simp [v, o h hh, hb h hh]
  obtain ⟨m, hm⟩ := hC H ho
  obtain ⟨γ, R, t⟩ := hm m le_rfl
  have gn : IsTowerGenerator H m γ := ⟨t.mem.1, t.two, t.gen⟩
  have ne : chi γ ≠ 1 := fun e => (zpow_pos (Nat.cast_pos.2 hp.out.pos) _).ne' (t.gen.symm.trans (by simp [e]))
  have n1 : toPadicComplex₂ (φ γ) - 1 ≠ 0 := fun e => ne (by
    rw [sub_eq_zero, map_eq_one_iff _ toPadicComplex₂.injective, one γ (lU gn.mem)] at e
    unfold lε logOf at e
    replace e := eq_one_of_padicLog_eq_zero (x := (epsL γ : Qp p)) (nr_iff.1 (hH γ gn.mem).2.2.2) e
    have : algebraMap ℚ_[p] (Qp p) (chi γ) = 1 := e
    exact Subtype.ext ((map_eq_one_iff _ (RingHom.injective _)).1 this))
  have fx : Fxd σC (CyclotomicKernelSubgroup₃ H) (v b γ) := fun h hh => by
    have k : γ⁻¹ * h * γ ∈ CyclotomicKernelSubgroup₃ H := CyclotomicGenerator.mem_cyclotomicKernelSubgroup (mul_mem (mul_mem (inv_mem gn.mem) (le hh)) gn.mem)
      (by rw [chi_mul, chi_mul, CharacterPowerDensity.chi_eq_one hh, mul_one, chi_inv_mul])
    have e := vm b γ gn.mem _ (le k)
    rw [vb _ k, show γ * (γ⁻¹ * h * γ) = h * γ by group, vm b h (le hh) γ gn.mem, vb h hh, o h hh] at e
    simpa using e
  generalize hx : v b γ = x at fx
  have fR := t.fix x fx
  have fR' : Fxd σC (CyclotomicKernelSubgroup₃ H) (R x) := fun h hh => fR h (cyclotomicKernelSubgroup_le_level H m hh)
  have fd : Fxd σC (CyclotomicKernelSubgroup₃ H) (x - R x) := fun h hh => by rw [map_sub, fx h hh, fR' h hh]
  obtain ⟨Y, fy, hy, -⟩ := (twistPerturbation_holds p ℂ_[p] σC H m γ C c R 1 1 (.of fun _ _ => toPadicComplex₂ (φ γ)) 1 A t C1 c0.le (by linarith)
    (fun _ _ g hg => fφ γ gn.mem g hg.1) (fun i j g _ => by rw [Subsingleton.elim i j, Matrix.one_apply_eq, map_one])
    (fun i j => by
      rw [Subsingleton.elim i j, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply, ← toPadicComplex₂.map_one, ← map_sub, norm_toCp_eq]
      exact (hH γ gn.mem).2.2.1.le) (fun _ _ => by simpa using c0.le)).2 (.of fun _ _ => x - R x) ‖x - R x‖
    (fun _ _ => ⟨fd, by simpa [t.id _ fR] using t.add _ _ fd fR'⟩) fun _ _ => le_rfl
  replace hy : toPadicComplex₂ (φ γ) * σC γ (Y 0 0) - Y 0 0 = x - R x := by simpa [Matrix.mul_apply] using congrFun₂ hy 0 0
  obtain ⟨r, fr, hr⟩ : ∃ r, Fxd σC (Hmm H m) r ∧ (toPadicComplex₂ (φ γ) - 1) * r = R x :=
    ⟨R x / (toPadicComplex₂ (φ γ) - 1), fun g hg => by rw [map_div₀, map_sub, fR g hg, fφ γ gn.mem g hg.1, map_one], mul_div_cancel₀ _ n1⟩
  refine ⟨b + Y 0 0 + r, (ev_open (Hmm_open ho m)).mono fun g hg => sub_eq_zero.1 ?_⟩
  obtain ⟨𝓕, n, h, hh, T⟩ := CharacterPowerDensity.dense_pts (Hmm_open ho m) t.mem ne gn.lt (fun g hg => t.gen ▸ hg.2) hg
  replace hh := Hinf_le_Hinf_of_le (Hmm_le H m) hh
  have v0 : ∀ k : ℕ, v (b + Y 0 0 + r) (γ ^ k * h) = 0 := fun k => by
    induction k with
    | zero => simp [v, hb h hh, (fy 0 0).1 h hh, o h hh, fr h (cyclotomicKernelSubgroup_le_level H m hh)]
    | succ k ih =>
      rw [pow_succ', mul_assoc, vm _ _ gn.mem _ (mul_mem (H.pow_mem gn.mem k) (le hh)), ih, map_zero]
      simp only [v, map_add, fr γ t.mem] at hx ⊢
      linear_combination hx - hy - hr
  have cv : ContinuousOn (v (b + Y 0 0 + r)) U := hc.sub ((((continuous_algebraMap (Qp p) ℂ_[p]).comp_continuousOn
    ch.cont).mul (A.cont _).continuousOn).sub continuousOn_const)
  exact tendsto_nhds_unique ((cv.continuousAt (oU.mem_nhds (lU hg.1))).tendsto.comp T)
    (tendsto_const_nhds.congr fun r => (v0 (n r)).symm)

theorem tate_h1_padicComplex (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) {y : Γ p → ℂ_[p]} (hc : ContinuousOn y H)
    (hy : ∀ g ∈ H, ∀ h ∈ H, y (g * h) = y g + toPadicComplex₂ (χ g : Qp p) * σC (cj s g) (y h)) : ∃ x u, ∀ᶠ g in 𝓝 1,
      toPadicComplex₂ (χ g : Qp p) * σC (cj s g) x = x ∧ y g = toPadicComplex₂ (lε g) * x + (toPadicComplex₂ (χ g : Qp p) * σC (cj s g) u - u) := by
  obtain ⟨w, rfl⟩ := (σC_surj s).comp_left y
  replace hc := (AddMonoidHomClass.isometry_of_norm (σC s) (norm_σC s)).comp_continuousOn_iff.1 hc
  simp only [Function.comp_apply, σC_tw, ← map_add, (σC s).injective.eq_iff] at hy
  have W := hasWt_iff.1 (hχ.hasWt ho s)
  generalize s⁻¹ (wt χ s) = a at W
  obtain ⟨U, le, o, φ, ch, e⟩ := exists_exp (H := H) (l := fun g => lε g * a)
    ⟨fun _ _ _ _ => by simp only [lε_mul, add_mul], continuousOnInFiniteExtension_logCyclotomic.1.mul continuousOn_const⟩ ho
  obtain ⟨t, t0, ht⟩ := (per_iff o (ch.mul' (((ch_of_isChar hχ).gal s⁻¹).mono le).inv)).2 ((W.smul (-1)).congr
    ((ev_open o).mono fun g hg => by
      have n := norm_eq hχ ho (le hg)
      rw [← div_eq_mul_inv, padicLogarithm_div ((norm_toCp_eq _).symm.trans (e g hg).1.norm) ((norm_gal _ _).trans n), (e g hg).2, padicLogarithm_galois n]
      simp only [map_sub, map_neg, map_one, lε]; ring))
  obtain ⟨V, oV, hV⟩ := ex_open ((ev_open o).and ht)
  have l : V ≤ U := fun g hg => (hV g hg).1
  have k : ∀ g ∈ V, ∀ x, toPadicComplex₂ (s⁻¹ (χ g)) * σC g (x * t) = toPadicComplex₂ (φ g) * σC g x * t := fun g hg x => by
    have : toPadicComplex₂ (s⁻¹ (χ g)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 (Units.ne_zero _))
    rw [map_mul, (hV g hg).2, map_mul, map_inv₀]; field_simp
  have c' : ContinuousOn (fun g => w g / t) V := (hc.mono (l.trans le)).div_const t
  have m : ∀ g ∈ V, ∀ h ∈ V, w (g * h) / t = w g / t + toPadicComplex₂ (φ g) * σC g (w h / t) := fun g hg h hh => by
    rw [div_eq_iff t0, add_mul, ← k g hg, div_mul_cancel₀ _ t0, div_mul_cancel₀ _ t0, hy g (le (l hg)) h (le (l hh))]
  obtain ⟨x, u, h⟩ : ∃ x u, ∀ᶠ g in 𝓝 1, toPadicComplex₂ (φ g) * σC g x = x ∧ w g / t = toPadicComplex₂ (lε g) * x + (toPadicComplex₂ (φ g) * σC g u - u) := by
    have one : ∀ g ∈ V, φ g = 1 ↔ lε g * a = 0 := fun g hg => by
      rw [← (e g (l hg)).2]; exact ⟨fun h => by simp [h], eq_one_of_padicLog_eq_zero (nr_iff.1 (e g (l hg)).1)⟩
    by_cases a0 : a = 0
    · simp only [a0, mul_zero, iff_true] at one
      obtain ⟨x, u, h⟩ := tate_h1 oV c' fun g hg h hh => by simpa only [one g hg, map_one, one_mul] using m g hg h hh
      refine ⟨toPadicComplex₂ x, u, ?_⟩
      filter_upwards [h, ev_fix x, ev_open oV] with g h f hg
      simp only [one g hg, map_one, one_mul, galois_toCp_comm, f, ← h, map_mul, lε, add_sub_cancel, and_self]
    · obtain ⟨u, h⟩ := h1_cyc oV (ch.mono l) (by simpa [a0] using one) c' m
      exact ⟨0, u, by simpa using h⟩
  refine ⟨σC s (x * t), σC s (u * t), ?_⟩
  filter_upwards [h, ev_open oV] with g h hg
  rw [σC_tw, σC_tw, k g hg, k g hg, h.1, Function.comp_apply, (div_eq_iff t0).1 h.2]
  simp only [map_mul, map_add, map_sub, galois_toCp_comm, gal_lε, true_and]; ring

end ArtinSoluble.P.DeRhamPeriods₂
