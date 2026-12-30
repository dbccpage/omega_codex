import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Kurihara
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Algebra
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ₀ χ : Z.Twist K} {u₀ : 𝕌 p} {𝔽 : Type} [Field 𝔽] {tw : Iwasawa W (Cl K.toSubgroup T) →+* 𝔽} {b : fr.Vec 𝔽}

theorem Input.exists_ample (H : Input t) (hK : t.Over K) (hS : IsLevel K S) : ∃ T, S ⊆ T ∧ Ample K.toSubgroup T ∧ ∀ w ∈ T \ S, w.IsDeep K :=
  (exists_imagQuad H.good hK).elim fun _ h => C.exists_ample H.odd h hS

variable (χ₀ tw b) in
structure Gen : Prop extends IsGeneric χ₀ tw b where
  H : Input t
  le : t.Over K
  level : IsLevel K T
  pt : IsPt T χ₀
  fin : IsOfFinOrder χ₀

def HasEq (u : Prop) (χ₀ : Z.Twist K) (F Δ : fr.Form T W) : Prop := ∃ μ : Polynomial _, μ.Monic ∧ (u → IsUnit (μ.coeff 0)) ∧ IsRoot χ₀ F Δ μ

namespace Gen
variable (G : Gen χ₀ tw b) {F Δ F' Δ' : fr.Form T W} {μ : Polynomial (Iwasawa W (Cl K.toSubgroup T))} {x : Iwasawa W (Cl K.toSubgroup T)}
include G

theorem bk {c} (h : Fin0 T fr χ c) : fr.Spans .univ χ c := h.sen.spans G.H.odd G.H.good G.le h.fin

theorem exists_fin (h : IsPt T χ) (fin : IsOfFinOrder χ) : ∃ c, Fin0 T fr χ c := (fr.exists_isSen (h.isCh G.level fin)).imp fun _ s => ⟨h, fin, s⟩

theorem of_fin {n} (F : Fin n → fr.Form T W) (hF : ∀ j, fr.IsForm (F j)) (Φ : MvPolynomial (Fin n) (Iwasawa W (Cl K.toSubgroup T)))
    (h : ∀ χ c r, Fin0 T fr χ c → OnBranch T χ₀ χ → Φ.eval₂ (ev T W χ).toRingHom (fun j => r * Mix.val (F j) χ c) = 0) :
    Φ.eval₂ tw (fun j => Gal.app (tw ∘ F j) b) = 0 :=
  (G.iff .univ χ₀ ⟨G.pt, fun _ _ => rfl⟩ ((G.exists_fin G.pt G.fin).elim fun _ h => (G.bk h).hyp) n F Φ hF).2 fun χ d br fin bk => by
    obtain ⟨c, a⟩ := G.exists_fin br.toIsPt (by simpa using fin.mul G.fin)
    obtain ⟨r, e⟩ := (G.bk a).ratio (W := W) G.H.odd G.H.good G.le bk
    simp only [fun j => e T _ G.level br.toIsPt (hF j)]; exact h χ c r a br

theorem eq_zero : tw x = 0 ↔ ∀ χ, OnBranch T χ₀ χ → IsOfFinOrder χ → ev T W χ x = 0 :=
  ⟨fun h χ br fin => (G.exists_fin br.toIsPt fin).elim fun c a => by
    simpa using (G.iff _ χ br (G.bk a).hyp 0 ![] (.C x) nofun).1 (by simpa) χ c br (by simp) (G.bk a).toBK,
   fun h => by simpa using G.of_fin ![] nofun (.C x) fun χ _ _ a br => by simpa using h χ br a.fin⟩

theorem bilin (h1 : fr.IsForm F) (h2 : fr.IsForm Δ) (h3 : fr.IsForm F') (h4 : fr.IsForm Δ')
    (h : ∀ χ c, Fin0 T fr χ c → Mix.val F χ c * Mix.val Δ χ c = Mix.val F' χ c * Mix.val Δ' χ c) :
    Gal.app (tw ∘ F) b * Gal.app (tw ∘ Δ) b = Gal.app (tw ∘ F') b * Gal.app (tw ∘ Δ') b := by
  simpa [sub_eq_zero] using G.of_fin ![F, Δ, F', Δ'] (fun j => by fin_cases j <;> assumption) (.X 0 * .X 1 - .X 2 * .X 3)
    fun χ c r a _ => by simp; linear_combination r ^ 2 * h χ c a

theorem root (h1 : fr.IsForm F) (h2 : fr.IsForm Δ) (h : hm tw μ (Gal.app (tw ∘ F) b) (Gal.app (tw ∘ Δ) b) = 0) : IsRoot χ₀ F Δ μ :=
  fun I χ c br bk => by
    have := (G.iff I χ br bk.hyp 2 ![F, Δ] (hm MvPolynomial.C μ (.X 0) (.X 1)) (Fin.forall_fin_two.2 ⟨h1, h2⟩)).1 (by rwa [eval_homogenization_X]) χ c br (by simp) bk
    rwa [eval_homogenization_X] at this

theorem hm_tw_eq_zero_of_forall (h1 : fr.IsForm F) (h2 : fr.IsForm Δ) (x0 : tw x ≠ 0)
    (h : ∀ χ c, Fin0 T fr χ c → OnBranch T χ₀ χ → ev T W χ x ≠ 0 → hm (ev T W χ).toRingHom μ (Mix.val F χ c) (Mix.val Δ χ c) = 0) :
    hm tw μ (Gal.app (tw ∘ F) b) (Gal.app (tw ∘ Δ) b) = 0 := by
  have := G.of_fin ![F, Δ] (Fin.forall_fin_two.2 ⟨h1, h2⟩) (.C x * hm MvPolynomial.C μ (.X 0) (.X 1))
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, eval_homogenization_X, homogenization_mul_mul, mul_eq_zero, or_iff_not_imp_left] at this
  exact this (fun χ c _ a br n _ => h χ c a br n) x0

theorem transfer (h1 : fr.IsForm F) (h2 : fr.IsForm Δ) (hU : IsLevel K U) (k : T ⊆ U) {u} {F' Δ' : fr.Form U W} (e : HasEq u χ₀ F' Δ')
    (x0 : tw x ≠ 0) {v} (hv : IsUnit v) (h : ∀ χ c, Fin0 T fr χ c → ev T W χ x ≠ 0 →
      ∃ r, Mix.val F χ c = r * Mix.val F' χ c ∧ ev T W χ v * Mix.val Δ χ c = r * Mix.val Δ' χ c) : HasEq u χ₀ F Δ := by
  have := zpFinite G.level
  obtain ⟨μ, m, hu, e⟩ := e
  refine ⟨(μ.map (lower K.toSubgroup W k).toRingHom).scaleRoots v, (Polynomial.monic_scaleRoots_iff _).2 (m.map _), fun h => ?_,
    G.root h1 h2 (G.hm_tw_eq_zero_of_forall h1 h2 x0 fun χ c a br n => ?_)⟩
  · rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map]; exact ((hu h).map _).mul (hv.pow _)
  obtain ⟨r, e1, e2⟩ := h χ c a n
  rw [hm_scaleRoots m, e1, show (ev T W χ).toRingHom v * _ = _ from e2, homogenization_mul_mul,
    show (ev T W χ).toRingHom.comp (lower K.toSubgroup W k).toRingHom = _ from congrArg AlgHom.toRingHom (ev_comp a.toIsPt G.level hU k)]
  exact mul_eq_zero_of_right _ (e _ χ c ⟨pt_mono a.toIsPt k, fun g hg => br.eq g (by simpa using (Cl.map le_rfl k).toMonoidHom.isOfFinOrder hg)⟩ (G.bk a).toBK)

theorem lambda : ∃ (Γ : Type) (_ : CommGroup Γ) (_ : TopologicalSpace Γ) (_ : IsFiniteZpModule p Γ) (j : Γ →ₜ* Cl K.toSubgroup T),
    IsDomain (Iwasawa W Γ) ∧ IsIntegrallyClosed (Iwasawa W Γ) ∧ (push W j).toRingHom.IsIntegral ∧
    (∃ N : ℕ, N ≠ 0 ∧ ∀ g, ∃ h, j h = g ^ N) ∧ Function.Injective (tw.comp (push W j).toRingHom) := by
  obtain ⟨Γ, _, _, z, j, a, b, c, d, e⟩ := exists_lambda W G.level
  exact ⟨Γ, _, _, z, j, a, b, c, d, (injective_iff_map_eq_zero _).2 fun x h => e χ₀ x G.pt fun χ br fin =>
    (G.eq_zero (x := push W j x)).1 h χ br (by simpa using fin.mul G.fin)⟩

theorem euler {g : Cl K.toSubgroup T} (hg : ¬ IsOfFinOrder g) : tw (1 - of W g) ≠ 0 := fun z => by
  obtain ⟨Γ, _, _, _, j, _, -, -, ⟨N, N0, hN⟩, inj⟩ := G.lambda
  obtain ⟨h, e⟩ := hN g
  have := isPrimitive_aeval (A := W) (g := h) (fun k => hg (.of_pow (e ▸ j.toMonoidHom.isOfFinOrder k) N0)) (P := 1 - Polynomial.X)
    fun e => by simpa using congrArg (Polynomial.eval 0) e
  rw [map_sub, map_one, Polynomial.aeval_X] at this
  rw [map_sub, map_one, sub_eq_zero] at z
  exact nonZeroDivisors.ne_zero this.mem_nonZeroDivisors (inj (by simp [e, ← z]))

theorem on_arc (h1 : fr.IsForm F) (h2 : fr.IsForm Δ) (e : HasEq False χ₀ F Δ) {c} (a : Fin0 T fr χ₀ c) {l} (hl : l ∈ V t K T)
    (ne : along Δ (ev T W χ₀) c l ≠ 0) : ∃ q, along F (ev T W χ₀) c l = q * along Δ (ev T W χ₀) c l ∧ ‖constantCoeff q‖ ≤ 1 ∧
      (‖constantCoeff q‖ = 1 → HasEq True χ₀ F Δ) := by
  have := zpFinite G.level
  have arc := fun Φ h => G.pt.along_eq_zero G.level ![F, Δ] c Φ l fun ψ hψ fin eq =>
    (G.iff _ χ₀ ⟨G.pt, fun _ _ => rfl⟩ (G.bk a).hyp 2 _ Φ (Fin.forall_fin_two.2 ⟨h1, h2⟩)).1 h ψ c
      ⟨hψ, fun g hg => eq g (l.toMonoidHom.isOfFinOrder hg).eq_one'⟩ fin (G.bk ⟨hψ, by simpa using fin.mul a.fin,
        isSen_congr a.sen fun i g hg => by simp [up, eq g (hl _ (fr.place_mem G.H.good G.le i) g hg)]⟩).toBK
  obtain ⟨μ, m, -, e⟩ := e
  obtain ⟨r, er, z⟩ := exists_root_of_hm_eq_zero m (fun z => ne (by simpa using arc (.X 1) (by simpa)))
    (G.hm_tw_eq_zero_of_forall (x := 1) h1 h2 (by simp) fun χ c a br _ => e _ χ c br (G.bk a).toBK)
  obtain ⟨Γ, _, _, _, j, _, -, hj, -⟩ := G.lambda
  obtain ⟨ν, m, irr, z⟩ := exists_irreducible _ hj tw ⟨μ, m, z⟩
  have z' : hm tw (ν.map (push W j).toRingHom) (Gal.app (tw ∘ F) b) (Gal.app (tw ∘ Δ) b) = 0 := by rw [er, hm_eq, z, mul_zero]
  have s := arc (hm MvPolynomial.C (ν.map (push W j).toRingHom) (.X 0) (.X 1)) (by rwa [eval_homogenization_X])
  rw [eval_homogenization_X] at s
  obtain ⟨q, eq, z⟩ := exists_root_of_hm_eq_zero (m.map _) ne s
  replace z := congrArg constantCoeff z
  rw [Polynomial.hom_eval₂, map_zero, Polynomial.eval₂_map] at z
  obtain ⟨le, un⟩ := root_norm m irr _ (fun x => by simpa using G.pt.norm_le G.level (push W j x))
    (fun x n => by simpa using G.pt.norm_lt G.level (mt ((local_push j).1 x) n)) z
  exact ⟨q, eq, le, fun h => ⟨_, m.map _, fun _ => by rw [Polynomial.coeff_map]; exact (un h).map _, G.root h1 h2 z'⟩⟩

end Gen

variable {F Δ : ∀ T, fr.Form T W} {d : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

variable (S W fr u₀) in
structure Setup : Prop where
  H : Input t
  le : t.Over K
  mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1
  wide : Wide t K S
  spreads : Spreads W fr
  zeta : ∀ a b : Fin fr.n → K.toSubgroup, (∀ i, ↑(a i) ∈ (fr.place i).D ∧ ↑(b i) ∈ (fr.place i).D) →
    ∃ (N : ℕ) (F : ∀ T, fr.Form T W), IsZ S u₀ F fun T => fr.den W a b T ^ N

namespace Setup
variable (E : Setup S W fr u₀) (hΔ : AllXi Δ)
include E

theorem gen (hT : IsLevel K T) (k : S ⊆ T) (h : IsPt T χ₀) (fin : IsOfFinOrder χ₀) :
    ∃ (𝔽 : Type) (_ : Field 𝔽) (tw : Iwasawa W (Cl K.toSubgroup T) →+* 𝔽) (b : fr.Vec 𝔽), Gen χ₀ tw b := by
  obtain ⟨𝔽, _, tw, b, G⟩ := E.spreads.generic T χ₀ (wide_mono E.wide hT k) h
  exact ⟨𝔽, _, tw, b, G, E.H, E.le, hT, h, fin⟩

theorem place (i) : fr.place i ∈ pPlaces p := above_conn_subset (t := t) ((fr.place_mem E.H.good E.le i).imp fun _ h => ⟨h.1.1, h.2⟩)

include hΔ

theorem form (hT : IsLevel K T) (k : S ⊆ T) : fr.IsForm (Δ T) := (hΔ T hT (wide_mono E.wide hT k).et).isForm E.H.odd E.H.good E.le hT

theorem descend (hF : IsZ S u₀ F d) (ch : Chain K.toSubgroup T U) (k : S ⊆ T) (h : IsPt T χ₀) (fin : IsOfFinOrder χ₀) {u}
    (e : HasEq u χ₀ (F U) (d U • Δ U)) : HasEq u χ₀ (F T) (d T • Δ T) := by
  induction ch with
  | refl => exact e
  | @step T U hT w hw φ hφ l hl _ ih =>
    obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hT k h fin
    have hU := hT.union (w.isPrimeSet_prime K)
    obtain ⟨_, ⟨u, rfl⟩, e1⟩ := hF.normed T hT k w hw φ hφ
    obtain ⟨v, hv, e2⟩ := hΔ.normed E.H E.le E.wide T hT k w hw φ hφ
    refine G.transfer (hF.form T hT k) (isForm_smul (E.form hΔ hT k) _) hU Set.subset_union_left
      (ih (k.trans Set.subset_union_left) (pt_mono h Set.subset_union_left) e) (G.euler fun h => hl (l.toMonoidHom.isOfFinOrder h).eq_one')
      (hv.mul u⁻¹.isUnit) fun χ c a n => ⟨(ev T W χ (u * (1 - of W (toCl _ T φ))))⁻¹, ?_⟩
    have := (u.isUnit.map (ev T W χ)).ne_zero
    rw [val_smul, val_smul, e1 χ c a, e2 χ c a, ← ev_lower a.toIsPt hT hU Set.subset_union_left, hF.low]
    simp only [map_mul, map_units_inv]
    constructor <;> field_simp

theorem C9_1 (cr : Cross t K S U W 1) (hU : IsLevel K U) (dU : ∀ w ∈ U \ pPlaces p, w.IsDeep K) (hF : IsZ S u₀ F d) {T₁} (h1 : IsLevel K.toSubgroup T₁)
    (k : S ⊆ T₁) (d1 : ∀ w ∈ T₁ \ S, w.IsDeep K) (h : IsPt T₁ χ₀) (fin : IsOfFinOrder χ₀)
    (ram : ∀ w ∈ S \ pPlaces p, ¬ w.IsDeep K → ¬ TrivOn (up χ₀) w.I) : HasEq False χ₀ (F T₁) (d T₁ • Δ T₁) := by
  have H := E.H
  obtain ⟨U₃, l, m, h3, -, d3, -, two⟩ := exists_two_dirs H.odd H.good E.le h1
  obtain ⟨T, kT, am, dT⟩ := H.exists_ample E.le ((h1.union hU.toIsPrimeSet).union h3.level.toIsPrimeSet)
  simp only [Set.union_subset_iff] at kT
  obtain ⟨⟨k1, kU⟩, k3⟩ := kT
  have deep : ∀ w ∈ T \ S, w.IsDeep K := fun w hw => by_contra fun n => n (dT w ⟨hw.1, by
    have np : w ∉ pPlaces p := fun h => hw.2 (E.wide.level.pPlaces_subset h)
    rintro ((h | h) | h) <;> apply n
    exacts [d1 w ⟨h, hw.2⟩, dU w ⟨h, np⟩, d3 w ⟨h, np⟩]⟩)
  refine E.descend hΔ hF (am.chain h1 k1) k h fin ?_
  have hT := am.level
  replace k := k.trans k1
  have wide := wide_mono E.wide hT k
  obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hT k (pt_mono h k1) fin
  obtain ⟨Γ, _, _, _, j, _, _, hj, -, inj⟩ := G.lambda
  refine (integral_of_valuations _ hj tw inj fun A f ef np => ?_).imp fun μ h => ⟨h.1, nofun, G.root (hF.form T hT k) (isForm_smul (E.form hΔ hT k) _) h.2⟩
  have ef' : ∀ x, (f x : 𝔽) = tw x := DFunLike.congr_fun ef
  obtain ⟨g, g', eg, eh, a1, a2, a3⟩ := two _ (.inl rfl)
  have nd := nondeg_of_pairs am E.mu ⟨g, g', eg, eh, l.comp (Cl.map le_rfl k3), m.comp (Cl.map le_rfl k3), by simp [a1, a2, a3]⟩ f np fun w hw n => by
    obtain ⟨g, hg, ne⟩ := not_forall₂.1 (ram w ⟨by_contra fun e => n (deep w ⟨hw.1, e⟩), hw.2⟩ n)
    refine ⟨g, hg, fun z => ne (Units.ext (Eq.symm ?_))⟩
    simpa [G.pt.ev_of hT, sub_eq_zero] using G.eq_zero.1 ((ef' _).symm.trans (congrArg Subtype.val z)) χ₀ ⟨G.pt, fun _ _ => rfl⟩ fin
  choose α αD αu using fun i => nd.one _ (hT.pPlaces_subset (E.place i))
  choose β βD βu using fun i => nd.dual _ (E.place i)
  obtain ⟨N, F', hF'⟩ := E.zeta α β fun i => ⟨αD i, βD i⟩
  obtain ⟨v, hv⟩ : ∃ v, f (fr.den W α β T ^ N) * v = 1 := IsUnit.exists_right_inv (by
    rw [map_pow, Frame.den, map_prod]
    exact (IsUnit.prod_univ_iff.2 fun i => by rw [← neg_mul_neg, neg_sub, neg_sub, map_mul]; exact (αu i).mul (βu i)).pow N)
  replace hv : tw (fr.den W α β T ^ N) * v = 1 := by rw [← ef']; exact congrArg Subtype.val hv
  obtain ⟨T', n, Q, test, l, hl, dvd⟩ := exists_test_dvd H.odd H.good E.le wide A f nd (b := b) (by rw [ef]; exact G.cycle)
  rw [ef] at dvd
  replace dvd := dvd _ (hΔ T' test.level (wide_mono wide test.level test.le).et)
  obtain ⟨x, _, x0, xy, kurihara₂⟩ := H.kurihara (a := 1) E.le cr kU deep wide (hF'.mono k) hΔ test tw fun w hw => by
    by_cases c : w ∈ T
    · obtain ⟨g, a, u⟩ := nd.one w c
      exact ⟨g, a, fun z => u.ne_zero (Subtype.ext ((ef' _).trans z)), (absurd c ·)⟩
    · obtain ⟨-, φ, l, hφ, hl⟩ := test.aux w ⟨hw.1, not_or.2 ⟨c, hw.2⟩⟩
      exact ⟨φ, hφ.mem_D, G.euler fun h => hl (l.toMonoidHom.isOfFinOrder h).eq_one', fun _ => hφ⟩
  obtain ⟨y, rfl⟩ := xy rfl
  have tay := fun {F : fr.Form T' W} h => isForm_taylor (F := F) H.good E.le h hT test.level test.le (tame_le hl) n
  have fZ := tay (hF'.form T' test.level (k.trans test.le))
  have key := G.bilin (isForm_smul (hF.form T hT k) (x * fr.den W α β T ^ N)) (tay (E.form hΔ test.level (k.trans test.le)))
    (isForm_smul fZ (x * y)) (isForm_smul (E.form hΔ hT k) (d T)) fun χ c a => by
      have := zpFinite hT
      have := kurihara₂ l (tame_le hl) n le_rfl χ a.toIsPt a.fin χ c c a.toIsPt
        (fun x => by rw [endo_eq (p := p) (push W _) fun g => by rw [push_of, Units.val_one, padicPow_one₂]]) (G.bk a).toBK (G.bk a).toBK
      simp only [val_smul, hF.val T hT k χ c a, hF'.val T hT k χ c a, map_mul, Nat.sub_self, pow_zero, mul_one] at this ⊢
      linear_combination ev T W χ (d T) * this
  by_cases z : Gal.app (tw ∘ taylor test.le l n (Δ T')) b = 0
  · obtain ⟨_, -, e⟩ := dvd _ (hF.form T hT k)
    exact ⟨0, zero_mem A, by rw [e, z, mul_zero, zero_mul]⟩
  obtain ⟨a, ha, e⟩ := dvd _ fZ
  rw [app_smul, app_smul, e, map_mul, map_mul] at key
  refine ⟨tw y * a * v, mul_mem (mul_mem (ef' y ▸ (f y).2) ha) v.2, mul_left_cancel₀ (mul_ne_zero x0 z) ?_⟩
  linear_combination v.1 * key - tw x * Gal.app (tw ∘ taylor test.le l n (Δ T')) b * Gal.app (tw ∘ F T) b * hv

end Setup
end ArtinSoluble.C.Mix.Wt0
