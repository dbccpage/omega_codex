import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.DeRhamRing
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
open PadicHodge.W (sD_mul)
variable {p : ℕ} [hp : Fact p.Prime] {H U : Subgroup (Γ p)} {χ ν : Γ p → (Qp p)ˣ} {s g : Γ p} {n m : ℤ} {x y : BdR p}
  {Ω Ω' : ℂ_[p]} {w : Γ p → BdR p}

theorem mem_of_eq {M S : Type} [Membership M S] {F : S} {a b : M} (h : a ∈ F) (e : b = a) : b ∈ F := e ▸ h

def dd (χ : Γ p → (Qp p)ˣ) (s g : Γ p) : BdR p →+ BdR p :=
  .mk' (fun x => al (χ g : Qp p) * σD (cj s g) x - x) fun _ _ => by rw [map_add]; ring
theorem twistedCoboundary_apply : dd χ s g x = al (χ g : Qp p) * σD (cj s g) x - x := rfl
theorem twistedCoboundary_one : dd 1 s g x = σD (cj s g) x - x := by simp [twistedCoboundary_apply]
theorem dd_mem_filtration (h : x ∈ Fil p n) : dd χ s g x ∈ Fil p n := sub_mem (fil_smul _ (fil_σ _ h)) h
theorem eventually_twistedCoboundary_smul (s : Γ p) (a : Qp p) : ∀ᶠ g in 𝓝 1, ∀ χ x, dd χ s g (al a * x) = al a * dd χ s g x :=
  (eventually_conj_nhds_one s (ev_fix a)).mono fun g e _ _ => by simp only [twistedCoboundary_apply, map_mul, galois_al, e]; ring
theorem twistedCoboundary_mem_fil_succ_iff (h : HasLeadingTerm₂ n x Ω) : dd χ s g x ∈ Fil p (n + 1) ↔ toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) g : Qp p) * σC (cj s g) Ω = Ω := by
  have : HasLeadingTerm₂ n (dd χ s g x) (toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) g : Qp p) * σC (cj s g) Ω - Ω) := by
    simpa [cyclotomic_conj₂, mul_assoc, twistedCoboundary_apply] using ((h.σ (cj s g)).smul (χ g)).sub h
  rw [fil_succ, ← sub_eq_zero (b := Ω)]; exact ⟨this.unique, fun e => e ▸ this⟩

def InvMod (χ : Γ p → (Qp p)ˣ) (s : Γ p) (n : ℤ) (x : BdR p) : Prop := ∀ᶠ g in 𝓝 1, dd χ s g x ∈ Fil p n
def IsPer (χ : Γ p → (Qp p)ˣ) (s : Γ p) (x : BdR p) : Prop := ∀ᶠ g in 𝓝 1, dd χ s g x = 0
theorem IsPer.mod (h : IsPer χ s x) (n : ℤ) : InvMod χ s n x := h.mono fun _ => mem_of_eq (zero_mem _)
theorem isPer_one : IsPer 1 s 1 := .of_forall fun _ => by simp [twistedCoboundary_apply]

section
variable (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ)
include ho hχ

theorem wt_iff : wt χ s = -n ↔ ∃ Ω ≠ 0, ∀ᶠ g in 𝓝 1, toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) g : Qp p) * σC (cj s g) Ω = Ω := by
  rw [← wt_zero_iff ho (char_mul hχ (char_zpow isChar_eps n)), wt_mul ho hχ (char_zpow isChar_eps n),
    wt_zpow ho isChar_eps, wt_eps, mul_one, add_eq_zero_iff_eq_neg]

theorem InvMod.wt (i : InvMod χ s m x) (h : HasLeadingTerm₂ n x Ω) (h0 : Ω ≠ 0) (l : n < m) : wt χ s = -n :=
  (wt_iff ho hχ).2 ⟨Ω, h0, i.mono fun _ k => (twistedCoboundary_mem_fil_succ_iff h).1 (fil_le k l)⟩

theorem InvMod.mem (i : InvMod χ s m x) (h : ∀ n < m, P.wt χ s = -n → x ∈ Fil p n → x ∈ Fil p (n + 1)) : x ∈ Fil p m := by
  by_contra k
  obtain ⟨n, Ω, a, b⟩ := exists_hasLeadingTerm_ne_zero (x := x) fun e => k (e ▸ zero_mem _)
  have l : n < m := not_le.1 fun l => k (fil_le a.mem l)
  have := a.le b (h n l (i.wt ho hχ a b l) a.mem); omega

theorem InvMod.ratio (i : InvMod χ s m x) (h : HasLeadingTerm₂ n x Ω) (h0 : Ω ≠ 0) (l : n < m) (j : InvMod χ s m y) :
    ∃ a, y - al a * x ∈ Fil p m := by
  have W : ∀ k : ℤ, P.wt χ s = -k → k = n := fun k e => by simpa using e.symm.trans (i.wt ho hχ h h0 l)
  obtain ⟨Ω', h'⟩ : y ∈ Fil p n := InvMod.mem ho hχ (j.mono fun _ k => fil_le k l.le) fun k l e => absurd (W k e) l.ne
  obtain ⟨a, e⟩ := exists_alg (s := s) (c := Ω' / Ω) ((i.and j).mono fun g ⟨i, j⟩ => by
    conv_rhs => rw [← (twistedCoboundary_mem_fil_succ_iff h).1 (fil_le i l), ← (twistedCoboundary_mem_fil_succ_iff h').1 (fil_le j l)]
    rw [mul_div_mul_left _ _ ((map_ne_zero _).2 (Units.ne_zero _)), map_div₀])
  refine ⟨a, InvMod.mem (s := s) ho hχ ?_ fun k _ w _ => fil_succ.2 ?_⟩
  · filter_upwards [i, j, eventually_twistedCoboundary_smul s a] with g i j e
    rw [map_sub, e]; exact sub_mem j (fil_smul a i)
  · simpa only [W k w, e, div_mul_cancel₀ _ h0, sub_self] using h'.sub (h.smul a)
end

structure Coc (U : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (s : Γ p) (w : Γ p → BdR p) : Prop where
  isOpen : IsOpen (U : Set (Γ p))
  char : IsChar U χ
  fix : ∀ g ∈ U, ∀ h ∈ U, cj s g (χ h : Qp p) = χ h
  cts : DeRhamContinuousOn U w
  mul : ∀ g ∈ U, ∀ h ∈ U, w (g * h) = w g + al (χ g : Qp p) * σD (cj s g) (w h)

theorem exists_cocycle_germ (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) {h : Γ p → Qp p} (hh : h ∈ Z1 H (ofChar χ)) (s : Γ p) :
    ∃ U, Coc U χ s fun g => al (h g) := by
  obtain ⟨U, o, e⟩ := ex_open ((ev_open ho).and (eventually_conj_nhds_one s ((continuousOnInFiniteExtension_char ho hχ).2.and (continuousOnInFiniteExtension_cocycle ho hχ hh).2)))
  have l : U ≤ H := fun g hg => (e g hg).1
  exact ⟨U, o, char_mono hχ l, fun g hg k hk => (e g hg).2.1 k (l hk), .of ((continuousOnInFiniteExtension_cocycle ho hχ hh).mono l), fun g hg k hk => by
    rw [(mem_cocycles_ofChar_iff.1 hh).1 g (l hg) k (l hk), galois_al, (e g hg).2.2 k (l hk), map_add, map_mul]⟩

namespace Coc
variable (c : Coc U χ s w)
include c

theorem shrink {P : Γ p → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ V, Coc V χ s w ∧ ∀ g ∈ V, P g := by
  obtain ⟨V, o, e⟩ := ex_open ((ev_open c.isOpen).and h)
  have l : V ≤ U := fun g hg => (e g hg).1
  exact ⟨V, ⟨o, char_mono c.char l, fun g hg k hk => c.fix g (l hg) k (l hk), c.cts.mono l,
    fun g hg k hk => c.mul g (l hg) k (l hk)⟩, fun g hg => (e g hg).2⟩

theorem cocycle_sub_twistedCoboundary (u : BdR p) : Coc U χ s fun g => w g - dd χ s g u :=
  ⟨c.1, c.2, c.3, c.cts.sub (((DeRhamContinuousOn.of (continuousOnInFiniteExtension_char c.1 c.2)).mul (.orbit s u)).sub (.const u)), fun g hg h hh => by
    simp only [c.mul g hg h hh, twistedCoboundary_apply, c.char.1 g hg h hh, Units.val_mul, map_mul, map_sub, galois_al, c.fix g hg h hh,
      conj_map_mul₂, sD_mul]; ring⟩

theorem sub_log (i : IsPer χ s x) : ∃ V, Coc V χ s fun g => w g - al (lε g) * x := by
  obtain ⟨V, c, i⟩ := c.shrink i
  refine ⟨V, c.1, c.2, c.3, c.cts.sub ((DeRhamContinuousOn.of continuousOnInFiniteExtension_logCyclotomic).mul (.const x)), fun g hg h hh => ?_⟩
  simp only [c.mul g hg h hh, lε_mul, map_add, map_sub, map_mul, galois_al, gal_lε, twistedCoboundary_apply] at i ⊢
  linear_combination al (lε h) * i g hg

theorem step (f : ∀ g ∈ U, w g ∈ Fil p n) : ∃ x ∈ Fil p n, ∃ u ∈ Fil p n, InvMod χ s (n + 1) x ∧
    ∀ᶠ g in 𝓝 1, w g - al (lε g) * x - dd χ s g u ∈ Fil p (n + 1) := by
  choose! y hy using show ∀ g ∈ U, ∃ Ω, HasLeadingTerm₂ n (w g) Ω from f
  have A : ∀ {x Ω} g, HasLeadingTerm₂ n x Ω → HasLeadingTerm₂ n (al (χ g : Qp p) * σD (cj s g) x) (toPadicComplex₂ ((χ * epsL ^ n : Γ p → (Qp p)ˣ) g : Qp p) * σC (cj s g) Ω) :=
    fun g h => by simpa [cyclotomic_conj₂, mul_assoc] using (h.σ (cj s g)).smul (χ g)
  obtain ⟨X, V, h⟩ := tate_h1_padicComplex (s := s) c.1 (char_mul c.2 (char_zpow isChar_eps n)) (c.cts.lead hy) fun g hg h hh =>
    (hy _ (mul_mem hg hh)).unique (c.mul g hg h hh ▸ (hy g hg).add (A g (hy h hh)))
  obtain ⟨x, hx⟩ := exists_leadingTerm n X
  obtain ⟨u, hu⟩ := exists_leadingTerm n V
  refine ⟨x, hx.mem, u, hu.mem, h.mono fun g h => (twistedCoboundary_mem_fil_succ_iff hx).2 h.1, ?_⟩
  filter_upwards [h, ev_open c.1] with g h hg
  have := ((hy g hg).sub (hx.smul (lε g))).sub ((A g hu).sub hu)
  rw [h.2, add_sub_cancel_left, sub_self] at this
  exact fil_succ.2 this

theorem step' (f : ∀ g ∈ U, w g ∈ Fil p n) (hw : wt χ s ≠ -n) : ∃ u ∈ Fil p n, ∀ g ∈ U, w g - dd χ s g u ∈ Fil p (n + 1) := by
  have Z : ∀ x ∈ Fil p n, InvMod χ s (n + 1) x → x ∈ Fil p (n + 1) := fun x hx i => i.mem c.1 c.2 fun k l e _ =>
    fil_le hx (by have : k ≠ n := fun h => hw (h ▸ e)
                  omega)
  obtain ⟨x, hx, u, hu, i, h⟩ := c.step f
  have v : ∀ᶠ g in 𝓝 1, g ∈ U ∧ w g - dd χ s g u ∈ Fil p (n + 1) := (ev_open c.1).and (h.mono fun g h =>
    mem_of_eq (add_mem h (fil_smul (lε g) (Z x hx i))) (by ring))
  refine ⟨u, hu, fun k hk => Z _ (sub_mem (f k hk) (dd_mem_filtration hu)) ?_⟩
  filter_upwards [v, eventually_conj_nhds_one k⁻¹ v] with g a b
  have e := (c.cocycle_sub_twistedCoboundary u).mul k hk _ b.1
  rw [show k * cj k⁻¹ g = g * k by unfold cj; group, (c.cocycle_sub_twistedCoboundary u).mul g a.1 k hk] at e
  exact mem_of_eq (sub_mem (fil_smul (χ k) (fil_σ (cj s k) b.2)) a.2) (by rw [twistedCoboundary_apply]; linear_combination e)

theorem cob (f : ∀ g ∈ U, w g ∈ Fil p n) (hw : ∀ m ≥ n, wt χ s ≠ -m) : ∃ u ∈ Fil p n, ∀ g ∈ U, w g = dd χ s g u := by
  obtain ⟨L, hL, h⟩ := fil_lim (n := n) (P := fun k x => ∀ g ∈ U, w g - dd χ s g x ∈ Fil p (n + k)) (by simpa using f)
    fun k x h => by simpa only [map_add, sub_sub, Nat.cast_succ, add_assoc] using (c.cocycle_sub_twistedCoboundary x).step' h (hw _ (by omega))
  refine ⟨L, hL, fun g hg => sub_eq_zero.1 (fil_sep (n := n) fun k => ?_)⟩
  obtain ⟨x, a, b⟩ := h k
  exact mem_of_eq (add_mem (a g hg) (dd_mem_filtration (χ := χ) (s := s) (g := g) b)) (by rw [map_sub]; ring)

end Coc

theorem InvMod.lift (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (i : InvMod χ s m x) :
    ∃ y, IsPer χ s y ∧ y - x ∈ Fil p m := by
  by_cases h : ∃ n < m, P.wt χ s = -n
  · obtain ⟨n, l, e⟩ := h
    obtain ⟨U, c⟩ := exists_cocycle_germ ho hχ (zero_mem _) s
    obtain ⟨V, c, i⟩ := (c.cocycle_sub_twistedCoboundary (-x)).shrink i
    simp only [Pi.zero_apply, map_zero, map_neg, sub_neg_eq_add, zero_add] at c
    obtain ⟨u, hu, h⟩ := c.cob i fun k _ => by simp [e]; omega
    exact ⟨x - u, (ev_open c.1).mono fun g hg => by rw [map_sub, h g hg, sub_self], by simpa⟩
  · exact ⟨0, .of_forall fun _ => map_zero _, by simpa using i.mem ho hχ fun n l e => absurd ⟨n, l, e⟩ h⟩

theorem exists_period (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ) (hw : wt χ s = -n) :
    ∃ x Ω, IsPer χ s x ∧ HasLeadingTerm₂ n x Ω ∧ Ω ≠ 0 := by
  obtain ⟨Ω, h0, h⟩ := (wt_iff ho hχ).1 hw
  obtain ⟨x, hx⟩ := exists_leadingTerm n Ω
  obtain ⟨y, i, e⟩ := InvMod.lift ho hχ (h.mono fun _ => (twistedCoboundary_mem_fil_succ_iff hx).2)
  exact ⟨y, Ω, i, hx.congr e (by omega), h0⟩

theorem Coc.h1 (c : Coc U χ s w) (f : ∀ g ∈ U, w g ∈ Fil p n) :
    ∃ x ∈ Fil p n, ∃ u ∈ Fil p n, IsPer χ s x ∧ ∀ᶠ g in 𝓝 1, w g = al (lε g) * x + dd χ s g u := by
  have A : ∀ m ≥ n, ∃ x ∈ Fil p n, ∃ u ∈ Fil p n, IsPer χ s x ∧ ∀ᶠ g in 𝓝 1, w g - al (lε g) * x - dd χ s g u ∈ Fil p m := by
    intro m l
    induction m, l using Int.le_induction with
    | base => exact ⟨0, zero_mem _, 0, zero_mem _, .of_forall fun _ => map_zero _, (ev_open c.1).mono (by simpa using f)⟩
    | succ m l ih =>
      obtain ⟨x, hx, u, hu, i, h⟩ := ih
      obtain ⟨V, c, f⟩ := ((c.sub_log i).choose_spec.cocycle_sub_twistedCoboundary u).shrink h
      obtain ⟨x', hx', u', hu', i', h⟩ := c.step f
      obtain ⟨y, j, e⟩ := i'.lift c.1 c.2
      exact ⟨x + y, add_mem hx (by simpa using add_mem (fil_le hx' l) (fil_le (m := n) e (by omega))), u + u', add_mem hu (fil_le hu' l),
        (i.and j).mono fun g h => by simp [h.1, h.2],
        h.mono fun g h => mem_of_eq (sub_mem h (fil_smul (lε g) e)) (by rw [map_add]; ring)⟩
  obtain ⟨m, l, hm⟩ : ∃ m ≥ n, ∀ k ≥ m, wt χ s ≠ -k := by
    by_cases h : ∃ k : ℤ, wt χ s = -k
    · obtain ⟨k, e⟩ := h
      exact ⟨n ⊔ (k + 1), le_sup_left, fun _ _ => by simp [e]; omega⟩
    · exact ⟨n, le_rfl, fun k _ e => h ⟨k, e⟩⟩
  obtain ⟨x, hx, u, hu, i, h⟩ := A m l
  obtain ⟨V, c, f⟩ := ((c.sub_log i).choose_spec.cocycle_sub_twistedCoboundary u).shrink h
  obtain ⟨u', hu', h⟩ := c.cob f hm
  exact ⟨x, hx, u + u', add_mem hu (fil_le hu' l), i, (ev_open c.1).mono fun g hg => by rw [map_add, ← h g hg]; ring⟩

def Res (s : Γ p) (w : Γ p → BdR p) (a : Qp p) : Prop := ∃ u, ∀ᶠ g in 𝓝 1, w g - al (lε g * a) - dd 1 s g u ∈ Fil p 1

variable {a b : Qp p} {v : Γ p → BdR p}

theorem res_al_iff_hasWeight {l : Γ p → Qp p} : Res s (fun g => al (l g)) a ↔ HasWt l s a := by
  have K : ∀ {u β} g, HasLeadingTerm₂ 0 u β → (al (l g) - al (lε g * a) - dd 1 s g u ∈ Fil p (0 + 1) ↔ toPadicComplex₂ (l g - lε g * a) = σC (cj s g) β - β) := by
    intro u β g h
    have := (leadingTerm_zero_al (l g - lε g * a)).sub ((h.σ (cj s g)).sub h)
    rw [zpow_zero, map_one, one_mul] at this
    rw [fil_succ, ← map_sub, twistedCoboundary_one, ← sub_eq_zero (a := toPadicComplex₂ _)]; exact ⟨this.unique, fun e => e ▸ this⟩
  rw [hasWeight_iff_eventually_conj_coboundary]
  refine ⟨fun ⟨u, h⟩ => ?_, fun ⟨β, h⟩ => (exists_leadingTerm 0 β).imp fun u k => h.mono fun g => (K g k).2⟩
  obtain ⟨β, k⟩ : u ∈ Fil p 0 := InvMod.mem (s := s) (H := ⊤) isOpen_univ char_triv (h.mono fun g h =>
    mem_of_eq (sub_mem (leadingTerm_zero_al (l g - lε g * a)).mem (fil_le h zero_le_one)) (by rw [map_sub]; ring)) fun n l e => by
      rw [wt_of_finOrder (H := ⊤) isOpen_univ (by simp)] at e
      simp at e; omega
  exact ⟨β, h.mono fun g => (K g k).1⟩

theorem Res.congr (h : Res s w a) (e : ∀ᶠ g in 𝓝 1, v g - w g ∈ Fil p 1) : Res s v a :=
  h.imp fun _ h => (h.and e).mono fun _ h => mem_of_eq (add_mem h.1 h.2) (by ring)
theorem Res.add : Res s v a → Res s w b → Res s (fun g => v g + w g) (a + b) := fun ⟨u, h⟩ ⟨u', k⟩ =>
  ⟨u + u', (h.and k).mono fun _ h => mem_of_eq (add_mem h.1 h.2) (by simp only [map_add, map_mul]; ring)⟩
theorem Res.smul (b : Qp p) : Res s w a → Res s (fun g => al b * w g) (b * a) := fun ⟨u, h⟩ =>
  ⟨al b * u, (h.and (eventually_twistedCoboundary_smul s b)).mono fun _ h => mem_of_eq (fil_smul b h.1) (by simp only [h.2, map_mul]; ring)⟩
theorem Res.unique (h : Res s w a) (k : Res s w b) : a = b := by
  have := (res_al_iff_hasWeight (l := fun _ => 0)).1 ((h.add (k.smul (-1))).congr (.of_forall fun g => by simp))
  linear_combination this.unique .zero

end ArtinSoluble.P.DeRhamPeriods₂
