import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Places
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderValues
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.Frame
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.IntegralForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms

noncomputable section
namespace ArtinSoluble.C.Mix.MixedFunctionalEquation
open Z Filter Topology Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T U I J : Set (Place p)} {χ ψ : Twist K}
  {X Y : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ} {v : ℕ → QPlace}
  {A A' : Dir p (Cl K.toSubgroup T) → PowerSeries (𝕌 p)}

variable (t S χ A) in
structure Interp : Prop where
  bdd : ∀ U, IsLevel K U → S ⊆ U → ∀ ψ Y, Alg B (t.Φ.indicator 1) ψ Y → (∀ w ∈ S, ∀ g : K.toSubgroup, ↑g ∈ w.D → ψ g = χ g) → HasLevelEventually K U Y →
    ∃ y, HasLim (fun m => vl t K U (above p t.conn) m (Y m)) y
  val : ∃ r r', ∀ l ∈ DirectionsTrivialOn K T S, A l = .C r' * (.C r * A l) ∧
    ∀ ξ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ, IsOfFinOrder ξ → ∀ ψ Y, Alg B (t.Φ.indicator 1) ψ Y → HasLevelEventually K T Y → (∀ g, ψ g = χ g * ξ (l (toCl _ _ g))) →
      ∃ y, HasLim (fun m => vl t K T (above p t.conn) m (Y m)) y ∧ (.C r * A l, y) ∈ PointsOnArcs.graph (emb (ξ (.ofAdd 1)).1 - 1)

theorem wt_bar (t : Typ B) : 1 - t.Φ.indicator 1 = t.bar.Φ.indicator (1 : GQ → ℤ) := (Set.indicator_compl _ _).symm

theorem bar_bar (t : Typ B) : t.bar.bar = t := by simp [Typ.bar, Zeta.conj_conj]

theorem Ctx.half (E : Ctx t K) {A A' : Dir p (Cl K.toSubgroup E.T) → PowerSeries (𝕌 p)} (lv : HasLevelEventually K E.T E.X) (hψ : IsPt E.T ψ)
    (dual : ∀ g, (E.χ g * ψ g : Qp p) = (ArtinSoluble.eps p g : ℤ_[p]) • 1) (h : Interp t E.S E.χ A) (h' : Interp t.bar E.S ψ A') :
    ∃ r, ∃ q₀ ≠ 0, ∀ l ∈ DirectionsTrivialOn K E.T E.S, ∃ q : PowerSeries (𝕌 p), q.constantCoeff = q₀ ∧ A' l⁻¹ = .C r * (q * A l) := by
  obtain ⟨r, _, k⟩ := h.val
  obtain ⟨s, s', k'⟩ := h'.val
  obtain ⟨r, q₀, n, g⟩ := Good.fe (E := E) (A := A) ⟨r, 1, one_ne_zero, fun l hl => ⟨1, map_one _, fun ξ f ψ Y n => by
    rw [one_mul]; exact (k l hl).2 ξ f ψ Y n.alg⟩⟩ fun U hU s _ ψ Y n => h.bdd U hU s ψ Y n.alg n.eq
  refine ⟨s' * r, q₀, n, fun l hl => (g l hl).imp fun q g => ⟨g.1, ?_⟩⟩
  obtain ⟨e, k'⟩ := k' _ (inv_mem hl)
  rw [e, map_mul, mul_assoc]
  refine congrArg _ (sub_eq_zero.1 (PointsOnArcs.eq_zero_one fun ξ f => ?_))
  obtain ⟨χ₁, p1, f1, e1⟩ := PointsOnArcs.exists_twist (E.alg.isPt E.fixed E.hT lv) l ξ f
  obtain ⟨ψ₁, p2, -, e2⟩ := PointsOnArcs.exists_twist hψ l⁻¹ ξ f
  have eq (w) (hw : w ∈ E.S) (g : K.toSubgroup) (hg : ↑g ∈ w.D) : χ₁ g = E.χ g := by rw [e1, hl w hw g hg, map_one, mul_one]
  obtain ⟨Y, a, b, c⟩ := E.alg.exists_twist E.fixed E.hS E.hT lv p1 f1 eq
  obtain ⟨y, y1, y2⟩ := g.2 ξ f χ₁ Y ⟨a, eq, c⟩ b e1
  have a := a.dual (isOpen_fixed E.fixed) p2 fun g => by
    rw [← dual, ← Units.val_mul, e1, e2, mul_mul_mul_comm, ← map_mul, ← ContinuousMonoidHom.mul_apply l, mul_inv_cancel]; simp
  obtain ⟨z, z1, z2⟩ := k' ξ f ψ₁ _ (wt_bar t ▸ a) (level_cyc_div E.fixed E.hT b) e2
  have := add_mem z2 (mul_mem (PointsOnArcs.C_mem _ (-1)) y2)
  rwa [Prod.mk_mul_mk, Prod.mk_add_mk, map_neg, RingHom.map_one, neg_one_mul, neg_one_mul, y1.unique z1, add_neg_cancel, ← sub_eq_add_neg] at this

theorem isPt_mono (h : IsPt S χ) (sub : S ⊆ T) : IsPt T χ := ⟨fun w n => h.unr w (mt (@sub w) n), h.pro⟩

variable (ht : t.Good) (hK : t.Over K)
include ht hK

theorem Interp.fe (fixed : IsFixedField K.toSubgroup) (hS : IsLevel K S) (hT : IsLevel K T) (sub : S ⊆ T) (deep : ∀ w ∈ T \ S, w.IsDeep K)
    (hχ : IsPt T χ) (hψ : IsPt T ψ) (dual : ∀ g, (χ g * ψ g : Qp p) = (ArtinSoluble.eps p g : ℤ_[p]) • 1)
    (alg : ∃ n > 0, ∀ g, ((χ g : Qp p) : ℂ_[p]) ^ n = t.eta (toAbsoluteGalois p g) ^ n)
    (reg : ∀ w ∈ S \ pPlaces p, ¬ TrivOn (Mix.up χ) w.D ∧ ¬ TrivOn (Mix.up ψ) w.D) (h : Interp t S χ A) (h' : Interp t.bar S ψ A') :
    ∃ q₀ ≠ 0, ∀ l ∈ DirectionsTrivialOn K T S, ∃ q : PowerSeries (𝕌 p), q.constantCoeff = q₀ ∧ A l = q * A' l⁻¹ := by
  obtain ⟨n, n0, e⟩ := alg
  obtain ⟨_, X, a⟩ := exists_algSeq fixed hT hχ
    (ht.isEta.alg.res (eventually_const.1 (Zeta.LimitFieldCharacters.ae_le (fieldSeq fixed) hK)) (isOpen_fixed fixed)) n0 e
  obtain ⟨a, lv⟩ := of_algSeq a hχ
  obtain ⟨_, _, -, k⟩ := Ctx.half ⟨S, T, χ, X, ht, hK, fixed, hS, hT, sub, a, deep, fun w h => (reg w h).1⟩ lv hψ dual h h'
  obtain ⟨r, q₀, n, k'⟩ := Ctx.half ⟨S, T, ψ, _, ht.bar, hK, fixed, hS, hT, sub, wt_bar t ▸ a.dual (isOpen_fixed fixed) hψ dual, deep,
    fun w h => (reg w h).2⟩ (A' := A) (level_cyc_div fixed hT lv) hχ (fun g => (mul_comm _ _).trans (dual g)) h' (by rwa [bar_bar])
  dsimp only at k k'
  have k' (l) (hl : l ∈ DirectionsTrivialOn K T S) := k' _ (inv_mem hl)
  simp only [inv_inv] at k'
  by_cases z : r = 0
  · refine ⟨1, one_ne_zero, fun l hl => ⟨1, map_one _, ?_⟩⟩
    obtain ⟨_, -, e⟩ := k l hl
    obtain ⟨_, -, e'⟩ := k' l hl
    rw [z, map_zero, zero_mul] at e'
    simp only [e, e', mul_zero]
  exact ⟨_, mul_ne_zero z n, fun l hl => let ⟨q, a, b⟩ := k' l hl; ⟨.C r * q, by simp [a], by rwa [mul_assoc]⟩⟩

variable {fr : Frame t K} {z : P.Roots p} {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [Coef p W]
  [CA.IsCNL W] [PComplete p W] {c : fr.Vec (𝕌 p)}

variable (z) in
theorem exists_star (hc : fr.Spans .univ χ c) : ∃ d, fr.IsStar z χ d ∧ fr.Spans .univ χ d := by
  classical
  have m (i) : fr.place i ∈ above p .univ := base_mem_above.2 trivial
  have li (i) := (Loc.lists fr i ht hK).2
  obtain ⟨d, hd⟩ := fr.exists_isStar z fun i => (hc.hyp i _).1 (m i) ((li i).off ⟨i, rfl⟩)
  refine ⟨d, hd, ⟨hc.hyp, hc.ne_eps, hc.gen, hd.mem, fun i h k => ?_⟩, fun i a h1 h2 => funext fun j => ?_⟩
  · rw [Frame.sub, if_pos (m i)] at k
    rw [hd.val i h k.1, k.2 z _ ((li i).off ⟨i, rfl⟩), map_zero]
  refine (ne_or_eq _ _).elim (h1 j) fun e => ?_
  obtain ⟨h, z1, z2⟩ := expStar_independent z B.odd (li i).isOpen (Loc.isChar fr χ i) (li i).inj
    (fun x => (hc.gen i).1 (m i) ⟨x.1, fun s h => x.2 s fun j => h ⟨_, (li i).off j⟩⟩) (fun j => (hc.hyp i _).1 (m i) ((li i).off j)) ⟨j, e⟩
  obtain ⟨h, rfl⟩ : ∃ y : 𝔾 p → Qp p, y ∘ decAt B (fr.base i) = h := ⟨_, Loc.inv_comp fr i h⟩
  have key (l) (e : fr.base l = fr.base i) : Gal.val (d l) (emb ∘ h) = 0 ↔ l ≠ j := by
    have := hd.val l h
    unfold Frame.H Frame.loc at this
    rw [e] at this
    rw [this z1, map_eq_zero]
    exact (z2 ⟨l, e⟩).trans Subtype.ext_iff.not
  have := h2 h z1
  rw [Fintype.sum_eq_single j fun l n => mul_eq_zero.2 ((ne_or_eq _ _).imp (h1 l) fun e => (key l e).2 n)] at this
  exact (mul_eq_zero.1 this).resolve_right fun h => (key j e).1 h rfl

omit ht hK in
theorem along_mem (hT : IsLevel K T) (hχ : IsPt T χ) (hψ : IsPt T ψ) {l : Dir p (Cl K.toSubgroup T)} {ξ : Multiplicative ℤ_[p] →ₜ* (Qp p)ˣ}
    (fin : IsOfFinOrder ξ) (e : ∀ g, ψ g = χ g * ξ (l (toCl _ _ g))) (F : fr.Form T W) (c) :
    (along F (ev T W χ) c l, Mix.val F ψ c) ∈ PointsOnArcs.graph (emb (ξ (.ofAdd 1)).1 - 1) := by
  have := ArtinSoluble.C.Lev.zpFinite hT.1
  obtain ⟨N, hN⟩ := (PointsOnArcs.of_fin fin).2
  obtain ⟨f, f1, f2⟩ := PointsOnArcs.exists_on_arc (W := W) (hχ.norm_le hT) l ξ ((PointsOnArcs.emb_sub _).trans_lt (PointsOnArcs.root_near (hN _)))
  obtain rfl := hψ.eq_ev hT f fun g => by rw [f2, hχ.ev_of hT]; simp [Mix.up, e]
  have := sum_mem (t := Fintype.piFinset fun i => (c i).support) fun g _ => mul_mem (PointsOnArcs.C_mem _ (∏ i, c i (g i))) (f1 (F g))
  convert this using 1
  ext
  · simp only [along, Gal.app, PowerSeries.coeff_mk, Prod.fst_sum, Prod.fst_mul, map_sum, PowerSeries.coeff_C_mul]
  · simp only [Mix.val, Gal.app, Prod.snd_sum, Prod.snd_mul, Function.comp]

theorem interp (fixed : IsFixedField K.toSubgroup) {u} {a b : Fin fr.n → K.toSubgroup} {N : ℕ} (hu : IsWtUnit u)
    (ha : ∀ i, ↑(a i) ∈ (fr.place i).D ∧ ↑(b i) ∈ (fr.place i).D) {F : ∀ T, fr.Form T W}
    (h : ∀ T, IsLevel K T → S ⊆ T → fr.IsZeta z u (fr.den W a b T ^ N) (F T)) (hS : IsLevel K S) (hT : IsLevel K T) (sub : S ⊆ T)
    (hχ : IsPt S χ) (d0 : ev S W χ (fr.den W a b S) ≠ 0) (hc : fr.Spans .univ χ c) : Interp t S χ (along (F T) (ev T W χ) c) := by
  obtain ⟨d, st, hd⟩ := exists_star ht hK z hc
  have mix : above p t.mixed ⊆ S := mixed_subset.trans (conn_subset.trans hS.2)
  obtain ⟨κ, κ0, key⟩ : ∃ κ ≠ 0, ∀ U, IsLevel K U → S ⊆ U → ∀ ψ Y, Alg B (t.Φ.indicator 1) ψ Y →
      (∀ w ∈ S, ∀ g : K.toSubgroup, ↑g ∈ w.D → ψ g = χ g) → HasLevelEventually K U Y →
      HasLim (fun m => vl t K U (above p t.conn) m (Y m)) (κ * Mix.val (F U) ψ d) := by
    obtain ⟨f, f0, hf⟩ : ∃ f ≠ 0, ∏ i, ((-t.Φ.indicator (1 : GQ → ℤ) (toAbsoluteGalois p (B.dec 1 (fr.s i) * fr.base i))).toNat.factorial : ℂ_[p]) = f :=
      ⟨_, Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), rfl⟩
    have u0 := norm_pos_iff.1 (one_pos.trans_eq (hu.norm (t.Φ.indicator 1)).symm)
    refine ⟨_, div_ne_zero ((map_ne_zero (algebraMap ℂ_[p] (𝕌 p))).2 (div_ne_zero f0 u0)) (pow_ne_zero N d0), fun U hU s ψ Y al e l => ?_⟩
    have pt := al.isPt fixed hU l
    have e (i) := e _ (mix (fr.place_mem ht hK i))
    have e1 (i) : fr.loc ψ i = fr.loc χ i := funext fun s => e i _ (by
      unfold Lines.inK
      split_ifs
      exacts [by simpa [Frame.place, Place.mem_D_smul, decAt, mul_assoc] using B.dec_mem_D 1 s, one_mem _])
    have e2 : ev U W ψ (fr.den W a b U ^ N) = ev S W χ (fr.den W a b S) ^ N := by
      simp only [Frame.den, map_pow, map_prod, map_mul, map_sub, map_one, AlgHom.commutes, pt.ev_of hU, hχ.ev_of hS]
      simp [Mix.up, fun i => e i _ (ha i).1, fun i => e i _ (ha i).2]
    have := (h U hU s).val ψ _ _ _ d pt (crit t) (al.isAlgSeq hU l) ⟨st.mem, by simpa only [e1] using st.val⟩
      (e2 ▸ pow_ne_zero N d0) fun h => absurd ((wt_one ht).symm.trans h) one_ne_zero
    rw [hf, e2] at this
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact ((HasLim.const _).mul this).congr ((sq_eq (Zeta.LimitFieldCharacters.setSeq_conn ht)).mono fun m e => by rw [vl, e]; field_simp)
  have ratio {c d} (hc : fr.Spans .univ χ c) (hd : fr.Spans .univ χ d) :
      ∃ r, ∀ l ∈ DirectionsTrivialOn K T S, .C r * along (F T) (ev T W χ) c l = along (F T) (ev T W χ) d l :=
    (hc.ratio (W := W) B.odd ht hK hd.toBK).imp fun r e l hl => PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_C_mul, ← Wt0.val_taylor hχ hS hT sub, ← Wt0.val_taylor hχ hS hT sub,
        e S _ hS hχ (Wt0.isForm_taylor ht hK (h T hT sub).form hS hT sub (fun w hw => hl w (mix hw)) n)]
  obtain ⟨r, hr⟩ := ratio hc hd
  obtain ⟨r', hr'⟩ := ratio hd hc
  refine ⟨fun U hU s ψ Y a e l => ⟨_, key U hU s ψ Y a e l⟩, κ * r, r' / κ, fun l hl => ?_⟩
  rw [map_mul, mul_assoc, hr l hl, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ κ0, hr' l hl]
  refine ⟨rfl, fun ξ f ψ Y a lv e => ⟨_, key T hT sub ψ Y a (fun w hw g hg => by rw [e, hl w hw g hg, map_one, mul_one]) lv, ?_⟩⟩
  rw [← Prod.mk_mul_mk]
  exact mul_mem (PointsOnArcs.C_mem _ κ) (along_mem hT (isPt_mono hχ sub) (a.isPt fixed hT lv) f e _ _)

end ArtinSoluble.C.Mix.MixedFunctionalEquation
