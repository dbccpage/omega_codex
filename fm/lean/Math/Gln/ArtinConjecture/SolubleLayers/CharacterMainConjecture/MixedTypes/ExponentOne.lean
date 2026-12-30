import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.ExponentOneCase
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GeneralCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FunctionalEquation

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ₀ χ ψ : Z.Twist K} {u₀ : 𝕌 p} {F Δ : ∀ T, fr.Form T W} {d : ∀ T, Iwasawa W (Cl K.toSubgroup T)}

theorem Gen.regular {𝔽 : Type} [Field 𝔽] {tw : Iwasawa W (Cl K.toSubgroup T) →+* 𝔽} {b : fr.Vec 𝔽} (G : Gen χ₀ tw b) {x}
    (reg : x ∈ nonZeroDivisors _) : tw x ≠ 0 := by
  obtain ⟨Γ, _, _, _, j, _, -, hj, -, inj⟩ := G.lambda
  exact fun e => by
    let _ := (push W j).toRingHom.toAlgebra
    obtain ⟨r, r0, d⟩ := (IsIntegral.isAlgebraic (R := Iwasawa W Γ) (hj x)).exists_nonzero_dvd reg
    exact r0 ((map_eq_zero_iff _ inj).1 (zero_dvd_iff.1 (e ▸ map_dvd tw d)))

theorem Setup.vanish (E : Setup S W fr u₀) (hT : IsLevel K T) (k : S ⊆ T) (h : IsPt T χ₀) (fin : IsOfFinOrder χ₀) {F : fr.Form T W} (hF : fr.IsForm F)
    (br : OnBranch T χ₀ ψ) (hyp : fr.Hyp .univ ψ)
    (z : ∀ᶠ χ in general K T W, OnBranch T χ₀ χ → IsOfFinOrder (χ / ψ) → ∃ c, fr.Spans .univ χ c ∧ Mix.val F χ c = 0)
    (χ c) (a : Fin0 T fr χ c) (b : OnBranch T χ₀ χ) : Mix.val F χ c = 0 := by
  obtain ⟨𝔽, _, tw, _, G⟩ := E.gen hT k h fin
  obtain ⟨x, reg, z⟩ := z
  have x0 := G.regular reg
  have := (G.iff _ ψ br hyp 1 (fun _ => F) (.C x * .X 0) fun _ => hF).2 fun χ c br fin bk => by
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mul_eq_zero, or_iff_not_imp_left]
    intro n
    obtain ⟨c', s, z⟩ := z χ br.toIsPt n br fin
    obtain ⟨r, e⟩ := s.ratio (W := W) E.H.odd E.H.good E.le bk
    rw [e T F hT br.toIsPt hF, z, mul_zero]
  simpa using (G.iff _ χ b (G.bk a).hyp 1 (fun _ => F) (.X 0) fun _ => hF).1 (by simpa [x0] using this) χ c b (by simp) (G.bk a).toBK

theorem branch_mono (br : OnBranch S χ₀ χ) (k : S ⊆ T) : OnBranch T χ₀ χ :=
  ⟨pt_mono br.toIsPt k, fun g hg => br.eq g (by simpa using (Cl.map le_rfl k).toMonoidHom.isOfFinOrder hg)⟩

theorem Setup.vanish_chain (E : Setup S W fr u₀) (hF : IsZ S u₀ F d) (ch : Chain K.toSubgroup T U) (k : S ⊆ T) (h : IsPt T χ₀) (fin : IsOfFinOrder χ₀)
    (z : ∀ χ c, Fin0 U fr χ c → OnBranch U χ₀ χ → Mix.val (F U) χ c = 0) : ∀ χ c, Fin0 T fr χ c → OnBranch T χ₀ χ → Mix.val (F T) χ c = 0 := by
  induction ch with
  | refl => exact z
  | @step T U hT w hw φ hφ l hl _ ih =>
    have := zpFinite hT
    obtain ⟨𝔽, _, tw, b, G⟩ := E.gen hT k h fin
    obtain ⟨u, hu, e⟩ := hF.normed T hT k w hw φ hφ
    refine E.vanish hT k h fin (hF.form T hT k) ⟨h, fun _ _ => rfl⟩ ((G.exists_fin h fin).elim fun _ h => (G.bk h).hyp)
      ((general_ne hT (fun h => hl (l.toMonoidHom.isOfFinOrder h).eq_one') 1).mono fun χ n br f =>
        (G.exists_fin br.toIsPt (by simpa using f.mul fin)).imp fun c a => ⟨G.bk a, ?_⟩)
    have := ih (k.trans Set.subset_union_left) (pt_mono h Set.subset_union_left) z χ c (a.mono Set.subset_union_left) (branch_mono br Set.subset_union_left)
    rw [e χ c a, map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (hu.map _).ne_zero (euler_ne a.toIsPt hT n))

theorem Setup.nonzero (E : Setup S W fr u₀) (h : IsPt S χ₀) (fin : IsOfFinOrder χ₀) : ∃ (α β : Fin fr.n → K.toSubgroup) (T : _),
    (∀ i, ↑(α i) ∈ (fr.place i).D ∧ ↑(β i) ∈ (fr.place i).D) ∧ IsLevel K.toSubgroup T ∧ S ⊆ T ∧ (∀ w ∈ T \ S, w.IsDeep K) ∧
    ∀ (N : ℕ) (F : ∀ T, fr.Form T W), IsZ S u₀ F (fun T => fr.den W α β T ^ N) → ∀ U, Chain K.toSubgroup T U →
      ¬ ∀ χ c, Fin0 U fr χ c → OnBranch U χ₀ χ → Mix.val (F U) χ c = 0 := by
  have H := E.H
  have hS := E.wide.level
  obtain ⟨U₃, l₃, m, h3, hl₃, d3, mS, two⟩ := exists_two_dirs H.odd H.good E.le hS
  have l1 : l₃ ≠ 1 := by rintro rfl; obtain ⟨g, _, -, -, e, -⟩ := two _ (.inl rfl); simpa using e.symm
  obtain ⟨T₁, k1, am, d1⟩ := H.exists_ample E.le (hS.union h3.level.toIsPrimeSet)
  obtain ⟨k1, k3⟩ := Set.union_subset_iff.1 k1
  replace d1 : ∀ w ∈ T₁ \ S, w.IsDeep K := fun w hw => by_contra fun n =>
    n (d1 w ⟨hw.1, fun e => e.elim hw.2 fun e => n (d3 w ⟨e, fun e => hw.2 (hS.pPlaces_subset e)⟩)⟩)
  obtain ⟨n, hn⟩ := (h.isCh hS fin).orderOf_eq
  obtain ⟨ν, ν2, ν1⟩ := exists_char p (𝕌 p) (n + 1)
  have full := fun g => twist_order (g := g) hn n.lt_succ_self m ν1 ν2
  have chν : IsCh U₃ (chr m ν) := .of_cl h3.level _ fun _ => ν1 _
  have ch := ((h.isCh hS fin).mono am.level k1).mul (chν.mono am.level k3)
  have eq : ∀ g, m (toCl _ U₃ g) = 1 → (up χ₀ * chr m ν) g = up χ₀ g := fun g e => by simp [chr, e]
  generalize up χ₀ * chr m ν = χ at full ch eq
  have ad : Adm t χ := ⟨fun k => by obtain ⟨_, g, -, -, -, -, e⟩ := two _ (.inl rfl); exact (full g e).1 (by simp [k]),
    fun D hD => by obtain ⟨_, g, -, a, -, -, e⟩ := two D hD; exact ⟨g, a, (full g e).2.1⟩⟩
  have lev : Lev t T₁ χ := ⟨⟨ch, E.le, (wide_mono E.wide am.level k1).et⟩, fun w hw e => d1 w ⟨hw.1, fun k =>
    (mS w k).elim fun g a => (full g a.2).1 (e g a.1)⟩, dir_mono le_rfl k3 ⟨l₃, hl₃, l1⟩⟩
  obtain ⟨T', T, r, k', dT, sp, nr, lz, lx⟩ := H.class_number W ad lev
  have kT := k'.trans sp.subset
  have k := k1.trans kT
  have hT := sp.level
  have aT := fun i => at_of lev.toAt ((ch.pow i).mono hT kT) kT
  obtain ⟨l, ne⟩ := not_forall.1 (mt PolyFn.ext ((prod_ne_zero_iff (s := gens χ)).2 fun i hi => (sp.prime (χ ^ i) ⟨i, hi, rfl⟩).ne_zero))
  replace lz := (Rep.prod _ fun i => rep_gm H.germs (aT i)).lead lz l
  replace lx := (Rep.prod _ fun i => rep_gm (isGerms_xiGerms W H.odd H.good) (aT i)).lead lx l
  rw [map_zero] at ne
  rw [map_mul, AlgHom.commutes] at lz
  choose ψ hψ fψ eψ using fun i => exists_up (aT i).toIsCh
  choose α αD α1 using fun i => mS _ (hS.pPlaces_subset (E.place i))
  choose β βD β1 using fun i => exists_eps K (E.place i)
  refine ⟨α, β, T, fun i => ⟨αD i, βD i⟩, hT, k, fun w hw => by_contra fun n => n (dT w ⟨hw.1, fun e => n (d1 w ⟨e, hw.2⟩)⟩), fun N F hF U chain z => ?_⟩
  have d0 : ∀ i ∈ gens χ, ev T W (ψ i) (fr.den W α β T ^ N) ≠ 0 := fun i hi => by
    rw [map_pow, Frame.den, map_prod]
    refine pow_ne_zero _ (prod_ne_zero_iff.2 fun j _ => ?_)
    simp only [map_mul, map_sub, map_one, (hψ i).ev_of hT, eψ, AlgHom.commutes, Coef.zp, mul_ne_zero_iff, sub_ne_zero]
    exact ⟨fun e => (full _ (α1 j)).1 ((ch.pow_iff (mem_filter.1 hi).2 _).1 (Units.ext e)), fun e => β1 j _ (ch.pow i).orderOf_pos.ne'
      (padic_injective (Z.ofZp p) (by rw [map_pow, ← e, ← Units.val_pow_eq_pow_val, apply_pow_orderOf]; simp))⟩
  have br : OnBranch T χ₀ (ψ 1) := ⟨hψ 1, fun g hg => Units.map_injective (f := (emb (p := p)).toMonoidHom) emb.injective (show up _ g = up _ g by
    rw [eψ, pow_one χ, eq g (by simpa using ((m.comp (Cl.map le_rfl (k3.trans kT))).toMonoidHom.isOfFinOrder hg).eq_one')])⟩
  replace z := E.vanish_chain hF chain k (pt_mono h k) fin z
  obtain ⟨c, s⟩ := fr.exists_isSen ((hψ 1).isCh hT (fψ 1))
  have := (hψ 1).along_eq_zero hT (fun _ : Fin 1 => F T) c (.X 0) l fun ψ a fin eq => (MvPolynomial.eval₂_X _ _ _).trans
    (z ψ c ⟨a, by simpa using fin.mul (fψ 1), isSen_congr s fun i g hg => by simp [up, eq g (l.2 _ (fr.place_mem H.good E.le i) g hg)]⟩
      ⟨a, fun g hg => (eq g (l.1.toMonoidHom.isOfFinOrder hg).eq_one').trans (br.eq g hg)⟩)
  rw [MvPolynomial.eval₂_X, along_eq_thetaZeroGerms H.good E.le hT (H.zero ⟨.one hT, E.le, (aT 1).et⟩) (hF.val T hT k) ⟨hψ 1, fψ 1, s⟩ l.2,
    hF.const T hT _ _ l.2, eψ, ← map_mul] at this
  rw [prod_eq_zero (ad.one_mem ch) ((mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (mul_ne_zero (ne_of_norm hF.norm) (d0 1 (ad.one_mem ch)))))] at lz
  exact mul_ne_zero (ne_of_norm nr) ne (lz.coeff.symm.trans (map_zero _))

theorem lead_of {n} {f : (𝕌 p)⟦X⟧} {c} (h : ∀ i ≤ n, coeff i f = 0 ^ (n - i) * c) : Lead n f c :=
  C.lead_iff.2 ⟨fun i hi => by rw [h i hi.le, zero_pow (by omega), zero_mul], by simpa using h n⟩

theorem Setup.proportional {S₀} (E : Setup S₀ W fr u₀) [IsFiniteZpModule p (Cl K.toSubgroup S)] {a : ℤ_[p]ˣ} (cr : Cross t K S₀ U W a) (kU : U ⊆ S)
    (deep : ∀ w ∈ S \ S₀, w.IsDeep K) (wide : Wide t K S) {α β : Fin fr.n → K.toSubgroup} (loc : ∀ i, ↑(α i) ∈ (fr.place i).D ∧ ↑(β i) ∈ (fr.place i).D)
    (hF : IsZ S u₀ (fun T => fr.den W α β T • F T) d) {n} {Q : Fin n → Marked p} (h : Test K S T Q)
    (hχ : IsPt S χ) (hψ : IsPt S ψ ∧ ∀ g, ψ g = χ (gpow S a g)) (nd : Nondeg (ev S W χ).toRingHom) (z : fr.OnZero χ)
    (aux : ∀ w ∈ T \ (S ∪ Lines.primes K Q), ∃ g : K.toSubgroup, w.IsFrob K g ∧ χ g ≠ 1) {c c'} (hc : fr.BK .univ χ c) (hc' : fr.BK .univ ψ c')
    (d0 : ev S W χ (fr.den W α β S) ≠ 0) (ne : Mix.val (F S) χ c ≠ 0) :
    ∃ (Δ : fr.Form T W) (r : _), fr.IsXi Δ ∧ ∀ l ∈ DirectionsTrivialOn K T S, Lead n (PowerSeries.C r * along (F T) (ev T W χ) c l) (Mix.val (taylor h.le l n Δ) ψ c') := by
  choose! Δ hΔ using fun T => fr.exists_isXi (T := T) W E.H.odd E.H.good E.le
  have hS := wide.level
  have := zpFinite h.level
  obtain ⟨x, y, (x0 : ev S W χ x ≠ 0), -, kurihara₂⟩ := E.H.kurihara E.le cr kU deep wide hF hΔ h (ev S W χ).toRingHom fun w hw => by
    by_cases c : w ∈ S
    · exact (nd.one w c).imp fun g a => ⟨a.1, a.2.ne_zero, (absurd c ·)⟩
    · exact (aux w ⟨hw.1, not_or.2 ⟨c, hw.2⟩⟩).imp fun g a => ⟨a.1.mem_D, euler_ne hχ hS a.2, fun _ => a.1⟩
  have xi := hΔ T h.level (wide_mono wide h.level h.le).et
  refine ⟨_, ev S W χ y * ev T W χ (fr.den W α β T) * Mix.val (Δ S) ψ c' / (ev S W χ x * ev S W χ (fr.den W α β S) * Mix.val (F S) χ c), xi, fun l hl => lead_of fun i hi => ?_⟩
  replace hl : l ∈ V t K T := tame_le fun w hw => hl w (hS.pPlaces_subset hw)
  have tay := fun {F : fr.Form T W} {n} f => isForm_taylor (F := F) E.H.good E.le f hS h.level h.le hl n
  have key := E.spreads.power S a _ _ _ _ wide (isForm_smul (hF.form S hS le_rfl) _) (tay (xi.isForm E.H.odd E.H.good E.le h.level))
    (isForm_smul (tay (hF.form T h.level h.le)) y) ((hΔ S hS wide.et).isForm E.H.odd E.H.good E.le hS) (kurihara₂ l hl i hi) χ hχ z ψ c c' hψ.1
    (fun x => by rw [← hψ.1.eq_ev hS ((ev S W χ).comp (push W (pw _ (a : ℤ_[p])))) fun g => by
      rw [AlgHom.comp_apply, push_of, ← toCl_gpow_eq_pw, hχ.ev_of hS, up_inj, hψ.2], AlgHom.comp_apply]) hc hc'
  rw [val_smul, val_smul, val_smul, val_taylor hχ hS h.level, along_smul (by
    simp [Frame.den, fun i => hl _ (fr.place_mem E.H.good E.le i) _ (loc i).1, fun i => hl _ (fr.place_mem E.H.good E.le i) _ (loc i).2]), coeff_C_mul] at key
  rw [map_mul, map_pow, map_zero] at key
  rw [coeff_C_mul]
  field_simp
  linear_combination -key

end ArtinSoluble.C.Mix.Wt0
