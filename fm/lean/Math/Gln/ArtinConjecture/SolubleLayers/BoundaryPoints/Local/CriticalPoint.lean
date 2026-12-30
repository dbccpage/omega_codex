import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
noncomputable section
namespace ArtinSoluble.D.Local
open PadicHodge (Γ Qp)
open R.Setting.Aux
variable {p : ℕ} [hp : Fact p.Prime] (D : Fields p) {g c : 𝔾 p}

theorem g₀_mem_F : D.g₀ ∈ D.F := D.Ω_galois.1 D.g₀_mem

theorem g₀_notMem_E : D.g₀ ∉ D.E.E := D.g₀_notMem

theorem exists_plus : ∃ F : LimitField p, D.F ≤ F ∧ ∀ g, g ∈ D.𝔨 ↔ g ∈ F ∧ g ∈ D.E.E := by
  have c : complexConjugation p ∈ D.F.toSubgroup.normalCore := D.F_real
  have nE : complexConjugation p ∉ D.E.E := by simpa using D.E.complex 1
  refine ⟨⟨D.𝔨.toSubgroup ⊔ D.F.toSubgroup.normalCore, Subgroup.isOpen_mono le_sup_left D.𝔨.isOpen⟩,
    fun g hg => ?_, fun g => ⟨fun h => ⟨Subgroup.mem_sup_left h, D.𝔨_le h⟩, fun ⟨h, e⟩ => ?_⟩⟩
  · by_cases e : g ∈ D.E.E
    · exact Subgroup.mem_sup_left (D.le_𝔨 ⟨hg, e⟩)
    exact (Subgroup.mul_mem_cancel_right _ (Subgroup.mem_sup_right c)).1 (Subgroup.mem_sup_left
      (D.le_𝔨 ⟨mul_mem hg (Subgroup.normalCore_le _ c),
        (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (iff_of_false e nE)⟩))
  · obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
    exact mul_mem hk (D.le_𝔨 ⟨Subgroup.normalCore_le _ hn, (mul_mem_cancel_left (D.𝔨_le hk)).1 e⟩)

structure IsAnti (l : 𝔾 p → ℤ_[p]) : Prop where
  mul : ∀ a ∈ D.𝔨, ∀ b ∈ D.𝔨, l (a * b) = l a + l b
  cont : ContinuousOn l D.𝔨
  fixed : ∀ g, toAbsoluteGalois p g = 1 → l g = 0
  unr : ∀ w ∉ pPlaces p, ∀ g ∈ D.𝔨, g ∈ w.I → l g = 0
  anti : ∀ c ∈ D.F, c ∉ D.E.E → ∀ g ∈ D.𝔨, l (c * g * c⁻¹) = -l g

def H𝔨 (g : 𝔾 p) : Subgroup (Γ p) := D.𝔨.toSubgroup.comap (conjLoc g D.loc).toMonoidHom

theorem isOpen_H𝔨 (g) : IsOpen (H𝔨 D g : Set (Γ p)) := D.𝔨.isOpen.preimage (conjLoc g D.loc).continuous

def wtAt (l : 𝔾 p → ℤ_[p]) (g : 𝔾 p) : Qp p := P.wtHom (fun s => zq (l (g * D.loc s * g⁻¹))) 1

theorem wtAt_loc (l g s) : wtAt D l (g * (D.loc s)⁻¹) = P.wtHom (fun s => zq (l (g * D.loc s * g⁻¹))) s := by
  conv_rhs => rw [← one_mul s, ← P.wtHom_conj]
  simp [wtAt, mul_assoc]

namespace IsAnti
variable {D} {l : 𝔾 p → ℤ_[p]} (h : IsAnti D l)
include h

theorem conj (hc : c ∈ D.𝔨) (hg : g ∈ D.𝔨) : l (c * g * c⁻¹) = l g := by
  rw [h.mul _ (mul_mem hc hg) _ (inv_mem hc), add_comm, ← h.mul _ (inv_mem hc) _ (mul_mem hc hg), inv_mul_cancel_left]

theorem isCoord (L : D.TotallyRealLayer) : L.IsCoord (pPlaces p) fun g => l g := by
  have m := fun g : L.G => K_le_𝔨 D (L.le g.2)
  exact ⟨⟨fun a b => h.mul _ (m a) _ (m b), h.cont.comp_continuous continuous_subtype_val m,
    fun w hw g => h.unr w hw _ (m g)⟩, fun g _ e => (congrArg l e).trans (h.anti _ (g₀_mem_F D) (g₀_notMem_E D) _ (m g)),
    fun γ hγ _ _ g _ _ e => (congrArg l e).trans (h.conj (D.le_𝔨 ⟨F_le L hγ.1, hγ.2⟩) (m g))⟩

theorem isHom (g) : P.IsHom (H𝔨 D g) fun s => (l (g * D.loc s * g⁻¹) : ℚ_[p]) :=
  ⟨fun a ha b hb => congrArg Subtype.val ((congrArg l (map_mul (conjLoc g D.loc) a b)).trans (h.mul _ ha _ hb)),
    continuous_subtype_val.comp_continuousOn (h.cont.comp (conjLoc g D.loc).continuous.continuousOn fun _ h => h)⟩

theorem hasWt (g s) : P.HasWt (fun s => zq (l (g * D.loc s * g⁻¹))) s (wtAt D l (g * (D.loc s)⁻¹)) := by
  rw [wtAt_loc]; exact (h.isHom g).isHom_algebraMap_comp.hasWt (isOpen_H𝔨 D g) s

theorem wtAt_mul (hc : c ∈ D.𝔨) (g) : wtAt D l (c * g) = wtAt D l g :=
  P.wtHom_congr ((ClassFieldsTheory.LA.ev_open (isOpen_H𝔨 D g)).mono fun s hs => by
    rw [← h.conj (g := g * D.loc s * g⁻¹) hc hs]; simp [mul_assoc])

theorem wtAt_anti (hc : c ∈ D.F) (hE : c ∉ D.E.E) (g) : wtAt D l (c * g) = -wtAt D l g := by
  have := (h.hasWt g 1).neg
  rw [map_one, inv_one, mul_one] at this
  exact P.HasWt.wtHom_eq (this.congr ((ClassFieldsTheory.LA.ev_open (isOpen_H𝔨 D g)).mono fun s hs => by
    rw [← map_neg, ← h.anti c hc hE (g * D.loc s * g⁻¹) hs]; simp [mul_assoc]))

end IsAnti

theorem exists_anti (hg : g ∈ D.E.E) : ∃ l : Fin (H𝔨 D g).index → 𝔾 p → ℤ_[p], (∀ i, IsAnti D (l i)) ∧
    (∀ j, ∃ s ∈ H𝔨 D g, PadicHodge.Deg s 0 0 ∧ ∀ i, l i (g * D.loc s * g⁻¹) = 0 ↔ i ≠ j) ∧
    ∀ x ∈ D.E.E, (∀ s, x * D.loc s * g⁻¹ ∉ D.𝔨) → ∀ i, ∀ s ∈ H𝔨 D x, PadicHodge.Deg s 0 0 → l i (x * D.loc s * x⁻¹) = 0 := by
  classical
  obtain ⟨F₀, le, m⟩ := exists_plus D
  have fix : IsFixedField D.𝔨.toSubgroup := fun g h => K_le_𝔨 D (D.K_fixed g h)
  obtain ⟨F, -, eF⟩ := exists_comap (U := F₀) fun g h => ((m g).1 (fix g h)).1
  obtain ⟨M, hM, eM⟩ := exists_comap fix
  have mF : ∀ g, toAbsoluteGalois p g ∈ F ↔ g ∈ F₀ := SetLike.ext_iff.1 eF
  have mM : ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ D.𝔨 := SetLike.ext_iff.1 eM
  obtain ⟨v, hv, hD, hI⟩ := D.isLoc.exists_inducedPlace
  have D' : (toAbsoluteGalois p g • v).D = ((toAbsoluteGalois p).comp (conjLoc g D.loc)).toMonoidHom.range := by
    ext x; rw [QPlace.mem_D_smul, hD]
    exact exists_congr fun s => ⟨fun e => by simp [e, mul_assoc], fun e => by simp [← e, mul_assoc]⟩
  have I' : ∀ x s, toAbsoluteGalois p (x * D.loc s * x⁻¹) ∈ (toAbsoluteGalois p x • v).I ↔ PadicHodge.Deg s 0 0 := fun x s => by
    simpa [QPlace.mem_I_smul, mul_assoc] using hI s
  have mE := fun {x} (hx : x ∈ D.E.E) s => mul_mem (mul_mem hx (loc_mem_E D s)) (inv_mem hg)
  obtain ⟨y, a, h1, h2, h3, h4⟩ := ClassicalResults.anticyclotomic_rank (p := p) (F := F) (n := (H𝔨 D g).index) hM
    ((toAbsGaloisRat_surjective (p := p)).forall.2 fun x h => (mF x).2 ((m x).1 ((mM x).1 h)).1)
    (Subgroup.relIndex_eq_two_iff.2 ⟨_, (mF _).2 (le D.c_mem_F), (toAbsGaloisRat_surjective (p := p)).forall.2 fun x hx => by
      have hx := (mF x).1 hx
      have e : x * D.c ∈ D.E.E ↔ (x ∈ D.E.E ↔ D.c ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
      rw [← map_mul, mM, mM, m, m, e]
      simp [hx, mul_mem hx (le D.c_mem_F), D.c_notMem_E]⟩)
    (fun c hc => by
      obtain ⟨s, rfl⟩ := isComplexConjugation_iff.1 hc
      rw [show s * Qb.conj * s⁻¹ = toAbsoluteGalois p (ofAbsGaloisRat p s * complexConjugation p * (ofAbsGaloisRat p s)⁻¹) by simp [complexConjugation], mF, mM]
      exact ⟨le (D.F_real _), fun h => D.E.complex _ (D.𝔨_le h)⟩) ((QPlace.char_smul (toAbsoluteGalois p g) v).trans hv)
    (by rw [D']; rintro _ ⟨⟨s, rfl⟩, h⟩; exact (mM _).2 ((m _).2 ⟨(mF _).1 h, mE hg s⟩))
    (by rw [D', ← Subgroup.index_comap, H𝔨, ← eM]; rfl)
  obtain ⟨r, hr⟩ : ∃ r : D.𝔨.toSubgroup →ₜ* M, ∀ x, (r x).1 = toAbsoluteGalois p x :=
    ⟨⟨((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict M fun x => (mM _).2 x.2,
      ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : _ → 𝔾 p → ℤ_[p], ∀ i x (h : x ∈ D.𝔨), l i x = (a i (r ⟨x, h⟩)).toAdd :=
    ⟨fun i x => if h : x ∈ D.𝔨 then (a i (r ⟨x, h⟩)).toAdd else 0, fun i x h => dif_pos h⟩
  have f0 : ∀ i x, toAbsoluteGalois p x = 1 → l i x = 0 := fun i x e => by
    rw [hl i x (fix x e), show r ⟨x, fix x e⟩ = 1 from Subtype.ext ((hr _).trans e)]; simp
  refine ⟨l, fun i => ⟨fun x hx z hz => ?_, ?_, f0 i, fun w hw x hx hI => ?_, fun c hc hE x hx => ?_⟩,
    fun j => ?_, fun x hx no i s hs d => ?_⟩
  · rw [hl i x hx, hl i z hz, hl i _ (mul_mem hx hz), ← toAdd_mul, ← map_mul, ← map_mul]; rfl
  · exact continuousOn_iff_continuous_restrict.2 (((a i).comp r).continuous.congr fun x => (hl i x x.2).symm)
  · rcases toAbsGaloisRat_eq_one_or_mem_inertia hw hI with e | ⟨z, hz, e⟩
    · exact f0 i x e
    · exact (hl i x hx).trans (h4 i z (fun s _ e => hz (by simp [← e, hv])) _ (by rwa [hr]))
  · rw [hl i x hx, hl i _ ((m _).2 ⟨mul_mem (mul_mem (le hc) ((m x).1 hx).1) (inv_mem (le hc)),
      (Subgroup.normal_of_index_eq_two D.E.index_eq).conj_mem _ (D.𝔨_le hx) c⟩)]
    exact h3 i _ ((mF _).2 (le hc)) (fun h => hE (D.𝔨_le ((mM _).1 h))) _ _ (by simp [hr])
  · obtain ⟨s, (e : toAbsoluteGalois p (g * D.loc s * g⁻¹) = _)⟩ := D'.le (QPlace.I_le_D _ (h1 j))
    have hs := (mM _).1 (e ▸ (y j).2)
    refine ⟨s, hs, (I' g s).1 (e ▸ h1 j), fun i => ?_⟩
    rw [hl i _ hs, ← h2, show r ⟨_, hs⟩ = y j from Subtype.ext ((hr _).trans e)]; rfl
  · refine (hl i _ hs).trans (h4 i (toAbsoluteGalois p x • v) (fun t ht e => ?_) _ (by rw [hr]; exact (I' x s).2 d))
    obtain ⟨u, hu⟩ := (hD ((toAbsoluteGalois p x)⁻¹ * t * toAbsoluteGalois p g)).1 (by rw [QPlace.mem_D, mul_smul, mul_smul, e, inv_smul_smul])
    exact no u ((m _).2 ⟨(mF _).1 (by simpa [hu, mul_assoc] using ht), mE hx u⟩)

theorem mem_span_wtAt (a : 𝔾 p → Qp p) (ha : ∀ k ∈ D.𝔨, ∀ g, a (k * g) = a g) :
    (fun g : D.E.E => a g) ∈ Submodule.span (Qp p) ((fun l (g : D.E.E) => wtAt D l g) '' {l | IsAnti D l}) := by
  classical
  have := Fintype.ofFinite (𝔾 p ⧸ D.𝔨.toSubgroup)
  rw [show (fun g : D.E.E => a g) = ∑ q : 𝔾 p ⧸ D.𝔨.toSubgroup,
      a q.out⁻¹ • fun x : D.E.E => if QuotientGroup.mk x.1⁻¹ = q then (1 : Qp p) else 0 from funext fun x => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul D.𝔨.toSubgroup x.1⁻¹
    simp [hk, ha _ (inv_mem k.2)]]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  obtain ⟨g, rfl⟩ := (QuotientGroup.mk_surjective.comp inv_surjective) q
  simp only [Function.comp, QuotientGroup.eq, inv_inv, OpenSubgroup.mem_toSubgroup]
  by_cases hg : g ∈ D.E.E; swap
  · convert Submodule.zero_mem _ using 1
    exact funext fun x => if_neg fun h => hg (inv_mem_iff.1 ((mul_mem_cancel_left x.2).1 (D.𝔨_le h)))
  obtain ⟨l, h, ind, unr⟩ := exists_anti D hg
  obtain ⟨c, hc⟩ := P.exists_wt_comb (isOpen_H𝔨 D g) _ (fun i => (h i).isHom g) (Fintype.card_fin _)
    (fun c hc j => by
      obtain ⟨s, hs, d, e⟩ := ind j
      have := hc s hs d
      rw [Fintype.sum_eq_single j fun i n => by simp [(e i).2 n]] at this
      simpa [e] using this)
    (fun s => if s ∈ H𝔨 D g then 1 else 0) fun s t ht => by simp only [mul_mem_cancel_right ht]
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (c i)
    (Submodule.subset_span (Set.mem_image_of_mem (fun l (g : D.E.E) => wtAt D l g) (a := {l | IsAnti D l}) (h i))) using 1
  ext ⟨x, hx⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases! no : ∀ s, x * D.loc s * g⁻¹ ∉ D.𝔨
  · have : ∀ i, wtAt D (l i) x = 0 := fun i => P.HasWt.wtHom_eq
      (((h i).isHom x).isHom_algebraMap_comp.hasWt_unram (isOpen_H𝔨 D x) fun s hs d => by simp [unr x hx no i s hs d])
    simpa [this] using no 1
  · obtain ⟨s, hs⟩ := no
    refine Eq.trans (if_congr ?_ rfl rfl) ((hc s).symm.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (c i * ·) ((wtAt_loc D (l i) g s).symm.trans ?_)))
    · rw [← inv_mem_iff, ← mul_mem_cancel_right hs]; simp [H𝔨, mul_assoc]
    · rw [← (h i).wtAt_mul hs]; simp [mul_assoc]

structure Crit where
  k : ℕ
  l : Fin k → 𝔾 p → ℤ_[p]
  anti : ∀ i, IsAnti D (l i)
  ξ : P.Chars p (Fin k)

def sqrtCyclotomicChar : D.GK →ₜ* (Qp p)ˣ := ⟨(Units.map zq.toMonoidHom).comp D.sqrtEps, Continuous.of_coeHom_comp
  (((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val).comp D.sqrtEps_spec.2.2)⟩

variable {D}

theorem log_half (L : D.TotallyRealLayer) {s} (hs : s ∈ L.H g) : P.logOf (L.half zq ∘ L.loc g) s = 2⁻¹ * P.logOf PadicHodge.epsL s := by
  rw [eq_inv_mul_iff_mul_eq₀ two_ne_zero, P.logOf, Function.comp, loc_eq L hs]
  refine (P.plog_pow (P.Log.norm_char (sqrtCyclotomicChar D) ⟨_, L.le hs⟩) 2).symm.trans (congrArg P.padicLogarithm ?_)
  change zq (D.sqrtEps _).1 ^ 2 = _
  rw [← map_pow, ← Units.val_pow_eq_pow_val, D.sqrtEps_spec.1]
  exact congrArg (fun u : ℤ_[p]ˣ => zq u.1) ((D.isLoc.smul g).eps s)

theorem hasWt_half (L : D.TotallyRealLayer) (g s) : P.HasWt (P.logOf (L.half zq ∘ L.loc g)) s 2⁻¹ := by
  simpa only [mul_one] using (P.HasWt.eps.const_mul 2⁻¹).congr
    ((ClassFieldsTheory.LA.ev_open (isOpen_H L g)).mono fun _ h => (log_half L h).symm)

namespace Crit
variable (X : Crit D)

def π : D.GK →ₜ* Multiplicative (Fin X.k → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd (X.l · g)) fun a b =>
    congrArg Multiplicative.ofAdd (funext fun i => (X.anti i).mul _ (K_le_𝔨 D a.2) _ (K_le_𝔨 D b.2)),
    continuous_ofAdd.comp (continuous_pi fun i =>
      (X.anti i).cont.comp_continuous continuous_subtype_val fun g => K_le_𝔨 D g.2)⟩

def χ : D.GK →ₜ* (Qp p)ˣ := sqrtCyclotomicChar D * X.ξ.comp X.π

theorem χ_eq (L : D.TotallyRealLayer) : ∃ (k : ℕ) (l : Fin k → L.G → ℤ_[p]) (ξ : P.Chars p (Fin k)),
    (∀ i, L.IsCoord (pPlaces p) (l i)) ∧ ∀ g, L.half zq g * ξ (.ofAdd (l · g)) = X.χ (Subgroup.inclusion L.le g) :=
  ⟨X.k, _, X.ξ, fun i => (X.anti i).isCoord L, fun _ => rfl⟩

def wt (g : 𝔾 p) : Qp p := 2⁻¹ + ∑ i, P.padicLogarithm (X.ξ (.ofAdd (Pi.single i 1)) : Qp p) * wtAt D (X.l i) g

theorem wt_mul (hc : c ∈ D.𝔨) (g) : X.wt (c * g) = X.wt g := by simp only [wt, (X.anti _).wtAt_mul hc]

theorem wt_anti (hc : c ∈ D.F) (hE : c ∉ D.E.E) (g) : X.wt (c * g) = 1 - X.wt g := by
  simp only [wt, (X.anti _).wtAt_anti hc hE, mul_neg, Finset.sum_neg_distrib]; ring

theorem wt_eq (L : D.TotallyRealLayer) (g s) :
    P.wt (X.χ.toMonoidHom.comp (Subgroup.inclusion L.le) ∘ L.loc g) s = X.wt (g * (D.loc s)⁻¹) := by
  refine P.HasWt.wt_eq (((hasWt_half L g s).add (.sum _ fun i => ((X.anti i).hasWt g s).const_mul _)).congr
    ((ClassFieldsTheory.LA.ev_open (isOpen_H L g)).mono fun t ht => ?_))
  refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (P.padicLogarithm_mul₂ (P.Log.norm_char (sqrtCyclotomicChar D) (Subgroup.inclusion L.le (L.loc g t)))
    (P.Log.norm_char X.ξ (.ofAdd (X.l · (L.loc g t))))).symm
  rw [P.padicLog_char_eq_sum X.ξ (X.l · (L.loc g t)), loc_eq L ht]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem hasWt (L : D.TotallyRealLayer) {τ : ZMod D.f} {k : ℤ} (h : ∀ s, P.Over D.f s τ → X.wt (D.loc s)⁻¹ = -k) :
    L.HasWt τ k (X.χ.toMonoidHom.comp (Subgroup.inclusion L.le)) := fun g hg s hs => by
  rw [X.wt_eq, X.wt_mul hg, h s hs]

end Crit

variable (D)

theorem exists_crit (a : 𝔾 p → Qp p) (ha : ∀ k ∈ D.𝔨, ∀ g, a (k * g) = a g) :
    ∃ X : Crit D, ∀ g ∈ D.E.E, X.wt g = a g := by
  obtain ⟨n, c, f, e⟩ := Submodule.mem_span_set'.1 (mem_span_wtAt D (a · - 2⁻¹) fun k hk g => by rw [ha k hk])
  choose l hl hf using fun i => (f i).2
  choose u hu lu using fun i => P.exists_padicLogarithm_eq₂ (c i)
  obtain ⟨ξ, hξ⟩ := P.exists_chars_eq u hu
  refine ⟨⟨n, l, hl, ξ⟩, fun g hg => eq_sub_iff_add_eq'.1 ?_⟩
  simpa [← hf, hξ, lu] using congrFun e ⟨g, hg⟩

def IsEmb (τ : ZMod D.f) (g : 𝔾 p) : Prop := ∃ s, P.Over D.f s τ ∧ g * D.loc s ∈ D.𝔨

theorem exists_critical (τ : ZMod D.f) (k N : ℤ) : ∃ X : Crit D,
    (∀ L : D.TotallyRealLayer, L.HasWt τ k (X.χ.toMonoidHom.comp (Subgroup.inclusion L.le))) ∧
    ∀ g ∈ D.E.E, (IsEmb D τ g → X.wt g = -k) ∧ (¬ IsEmb D τ g → X.wt g = N) := by
  classical
  obtain ⟨X, h⟩ := exists_crit D (fun g => if IsEmb D τ g then -k else N) fun c hc g =>
    if_congr (by simp only [IsEmb, mul_assoc, mul_mem_cancel_left hc]) rfl rfl
  exact ⟨X, fun L => X.hasWt L fun s hs => (h _ (inv_mem (loc_mem_E D s))).trans (if_pos ⟨s, hs, by simp⟩),
    fun g hg => ⟨fun e => (h g hg).trans (if_pos e), fun e => (h g hg).trans (if_neg e)⟩⟩

end ArtinSoluble.D.Local
