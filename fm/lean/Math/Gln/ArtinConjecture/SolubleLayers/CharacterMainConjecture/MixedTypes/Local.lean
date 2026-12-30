import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.Frame

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp)
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {I : Set QPlace} {χ ψ : Z.Twist K} {c d : fr.Vec (𝕌 p)}

theorem Frame.place_mem (ht : t.Good) (hK : t.Over K) (i) : fr.place i ∈ above p t.mixed := (Loc.lists fr i ht hK).1

namespace Loc

theorem wt_fin (fin : IsOfFinOrder χ) (i s) : P.wt (fr.loc χ i) s = 0 := P.wt_of_finOrder (isOpen_H fr i) fun _ _ =>
  (MonoidHom.mk' (fun χ : Z.Twist K => χ _) fun _ _ => rfl).isOfFinOrder fin

theorem isChar_dual {H} {μ : PadicHodge.Γ p → (Qp p)ˣ} (h : P.IsChar H μ) : P.IsChar H (PadicHodge.epsL / μ) :=
  ⟨fun a m b n => by simp only [Pi.div_apply, h.1 a m b n, P.PadicPeriodWeights.isChar_eps.1 a m b n, mul_div_mul_comm],
    (P.PadicPeriodWeights.isChar_eps.2.div h.2 fun _ _ => Units.ne_zero _).congr fun _ _ => Units.val_div_eq_div_val _ _⟩

theorem spans (h : fr.BK I χ c) (k : ∀ i, ∃ y ∈ Z1 fr χ i, ∀ j, fr.base j = fr.base i → (Gal.val (c j) (emb ∘ y ∘ inv fr i) = 0 ↔ j ≠ i)) :
    fr.Spans I χ c := by
  refine ⟨h, fun i a s z => funext fun j => by_contra fun n : a j ≠ 0 => ?_⟩
  have e := not_imp_comm.1 (s j) n
  obtain ⟨y, m, hy⟩ := k j
  rw [← inv_comp fr j y] at m
  have := z (y ∘ inv fr j) (by unfold Frame.H Frame.loc; rw [← e]; exact m)
  rw [Fintype.sum_eq_single j fun l ne => mul_eq_zero_of_ne_zero_imp_eq_zero fun n =>
    (hy l ((not_imp_comm.1 (s l) n).trans e.symm)).2 ne, mul_eq_zero_iff_left n] at this
  exact (hy j rfl).1 this rfl

theorem Cut.exists_rows {k U J G X : Type} [Field k] [Field U] [Fintype J] {Z : Submodule k (X → k)} {S} (C : Cut J Z S) (f : k →+* U) (v : G → X)
    (c : J → G →₀ U) (d : G →₀ U) (kc : ∀ j, ∀ h ∈ S, Gal.val (c j) (f ∘ h ∘ v) = 0) (kd : ∀ h ∈ S, Gal.val d (f ∘ h ∘ v) = 0)
    (i : ∀ a : J → U, (∀ h ∈ Z, ∑ j, a j * Gal.val (c j) (f ∘ h ∘ v) = 0) → a = 0) :
    ∃ a : J → U, ∀ h ∈ Z, Gal.val (d - ∑ j, a j • c j) (f ∘ h ∘ v) = 0 := by
  let _ := f.toAlgebra
  obtain ⟨l, hl⟩ : ∃ l : (G →₀ U) → (X → k) →ₗ[k] U, ∀ e h, l e h = Gal.val e (f ∘ h ∘ v) :=
    ⟨fun e => ∑ g ∈ e.support, e g • Algebra.linearMap k U ∘ₗ LinearMap.proj (v g), fun _ _ => LinearMap.sum_apply ..⟩
  have := C.exists_comb (fun j => l (c j)) (l d)
  simp only [hl] at this
  exact (this kc kd i).imp fun a e h m => by simpa [Gal.val, sub_eq_zero] using (e h m).symm

end Loc

theorem Frame.IsSen.spans (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (fin : IsOfFinOrder χ) (h : fr.IsSen (up χ) c) : fr.Spans .univ χ c := by
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  have w := Loc.wt_fin (fr := fr) fin
  have all : ∀ i, fr.place i ∈ above p .univ := fun i => base_mem_above.2 trivial
  have nb := fun i => not_bePeriod hp (Loc.isOpen_H fr i) (Loc.isChar fr χ i) (funext (w i))
  have o := (P.isOpen_ker_and_finite_order_of_padicLog χ fun g =>
    have f := (MonoidHom.mk (⟨fun χ : Z.Twist K => (χ g : Qp p), rfl⟩) fun _ _ => rfl).isOfFinOrder fin
    (P.padicLogarithm_eq_zero_iff f.norm_eq_one).2 f).1
  have key : ∀ i y, y ∘ decAt B (fr.base i) ∈ Loc.Z1 fr χ i →
      (Gal.val (c i) (emb ∘ y) = 0 ↔ expStar z (fr.loc χ i) (fr.s i) (y ∘ decAt B (fr.base i)) = 0) := fun i y m => by
    let N := (χ.toMonoidHom.ker.map K.toSubgroup.subtype).comap (Loc.dec fr i)
    have o : IsOpen (N : Set (PadicHodge.Γ p)) := (K.isOpen.isOpenMap_subtype_val _ o).preimage (Loc.dec_cont fr i)
    have n : ∀ s ∈ N, s ∈ fr.H i ∧ fr.loc χ i s = 1 := by
      rintro s ⟨⟨g, a⟩, b, (rfl : g = _)⟩; exact ⟨(Loc.H_eq fr i).ge a, (congrArg χ (inK_of_mem a)).trans b⟩
    have hom : P.IsHom N (y ∘ decAt B (fr.base i)) :=
      ⟨fun a u b v => by rw [m.1 a (n a u).1 b (n b v).1, Loc.ofChar_eq, (n a u).2, Units.val_one, one_mul], (m.2 .id).mono fun s u => (n s u).1⟩
    rw [h.wt i y (by
      rw [up, MonoidHom.ker_comp_of_injective _ _ (Units.map_injective emb.injective)]; rw [← N.closure_eq] at hom; exact hom), _root_.map_eq_zero,
      expStar_congr z (χ' := 1) (Filter.eventually_of_mem (o.mem_nhds N.one_mem) fun s u => (n s u).2) .rfl, expStar_one z hp o hom]
    exact (_root_.map_eq_zero (algebraMap (Qp p) ℂ_[p])).symm
  have l := fun i => (Loc.lists fr i ht hK).2
  refine Loc.spans ⟨fun i s => ⟨fun _ _ => ⟨0, by simp [w]⟩, absurd (all i)⟩,
    fun i e => by simpa [w] using P.wt_congr (s := 1) (Loc.isOpen_H fr i) e, fun i => ⟨fun _ e => nb i e.1, absurd (all i)⟩, fun i g m =>
      ⟨(h.mem i g m).1, Subgroup.map_subtype_le _ (h.mem i g m).2⟩, fun i y m => ?_⟩ fun i => ?_
  · rw [Frame.sub, if_pos (all i)] at m
    exact (key i y m.1).2 (m.2 z _ ((l i).off ⟨i, rfl⟩))
  · obtain ⟨y, m, e⟩ := expStar_independent z hp (l i).isOpen (Loc.isChar fr χ i) (l i).inj (fun e => nb i e.1) (fun _ => ⟨0, by simp [w]⟩) ⟨i, rfl⟩
    refine ⟨y, m, fun j b => ?_⟩
    have k := key j (y ∘ Loc.inv fr i)
    unfold Loc.Z1 Frame.H Frame.loc at k
    rw [b, Loc.inv_comp] at k
    exact (k m).trans ((e ⟨j, b⟩).trans Subtype.ext_iff.not)

theorem Frame.Spans.rows (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (h : fr.Spans I χ c) (k : fr.BK I χ d) (i) :
    ∃ a : {j // fr.base j = fr.base i} → 𝕌 p, ∀ y ∈ Loc.Z1 fr χ i, Gal.val (d i - ∑ j, a j • c j) (emb ∘ y ∘ Loc.inv fr i) = 0 := by
  refine (Loc.cut hp ht hK k i).1.exists_rows emb _ (c ·) _ (fun j y m => h.kill j _ ?_) (fun y m => k.kill i _ (by rwa [Loc.inv_comp])) fun a z => ?_
  · rw [← Loc.inv_comp fr i y] at m
    unfold Frame.sub Frame.place Frame.H Frame.loc Frame.typ
    rw [j.2]; exact m
  · have := h.indep i (fun j => if e : _ then a ⟨j, e⟩ else 0) (fun j n => dif_neg n) fun y m => by
      refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun j n => ?_) fun j => ?_).symm.trans (z _ m)
      · rw [dif_neg fun e => n ⟨⟨j, e⟩, rfl⟩, zero_mul]
      · rw [dif_pos j.2]
        refine congrArg _ (Loc.val_congr fun g m => ?_)
        obtain ⟨s, rfl⟩ := (Loc.D_eq fr i).le (show g ∈ _ by simpa only [Frame.place, j.2] using (Subgroup.mem_inf.1 (h.mem j g m)).1)
        simp [Loc.dec]
    exact funext fun j => by simpa [j.2] using congrFun this j

theorem Frame.Spans.ratio (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (h : fr.Spans I χ c) (k : fr.BK I χ d) :
    ∃ r, ∀ T (F : fr.Form T W), IsLevel K T → IsPt T χ → fr.IsForm F → val F χ d = r * val F χ c := by
  choose a ha using h.rows hp ht hK k
  refine (Loc.Supp.ratio (b := fr.base) (D := fun g => (g⁻¹ • B.place 1).D ⊓ K.toSubgroup) (c := c) (d := d)
    (null := fun i => {e | ∀ y ∈ Loc.Z1 fr χ i, Gal.val e (emb ∘ y ∘ Loc.inv fr i) = 0}) h.mem k.mem a ha).imp fun r e T F hT pt f =>
      e _ ⟨fun x m i e s z => ?_, fun x m i j n b => by simp only [Function.comp_apply, f.alt x m i j n b, map_neg]⟩
  have : IsFiniteZpModule p (Cl K.toSubgroup T) := zpFinite hT
  exact Loc.val_family (h.ne_eps i) ((algebraMap W _).comp (algebraMap ℤ_[p] W)) (ev T W χ).toRingHom emb (isRep_universalChar W hT).p_mem
    (fun a => ((ev T W χ).commutes _).trans (Coef.zp a)) (PointsOnArcs.spec W pt hT).1 s z (fun g => F (Function.update x i g)) (f.cocycleInEachVariable x m i)

theorem Frame.BK.exists_spans (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (h : fr.BK I χ c) : ∃ c, fr.Spans I χ c := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin fr.n → fr.Vec (𝕌 p) → Prop, ∀ i c, Q i c ↔ ∀ j, fr.base j = fr.base i →
    (∀ g ∈ (c j).support, g ∈ (fr.place i).D ⊓ K.toSubgroup) ∧
    (∀ y : 𝔾 p → Qp p, y ∘ decAt B (fr.base i) ∈ fr.sub I χ i → Gal.val (c j) (emb ∘ y) = 0) ∧
    ∃ y ∈ Loc.Z1 fr χ i, ∀ l, fr.base l = fr.base i → (Gal.val (c l) (emb ∘ y ∘ (decAt B (fr.base i)).invFun) = 0 ↔ l ≠ j) := ⟨_, fun _ _ => .rfl⟩
  have ex : ∀ i, ∃ c, Q i c := fun i => by
    obtain ⟨⟨Λ, o, k⟩, b⟩ := Loc.cut hp ht hK h i
    choose e he using fun j => (Loc.euler (h.ne_eps i)).exists_chain (LinearMap.proj j ∘ₗ Λ)
      fun y z => congrFun ((k y).1 (b (Loc.mem_B1 z))).2 j
    obtain ⟨c, hc⟩ : ∃ c : fr.Vec (𝕌 p), ∀ j m, c j = ((e ⟨j, m⟩).mapRange emb (map_zero _)).mapDomain fun s => (Loc.toLoc fr i s).1 :=
      ⟨fun j => dite _ _ fun _ => 0, fun j m => dif_pos m⟩
    have v : ∀ j m (y : 𝔾 p → Qp p), y ∘ decAt B (fr.base i) ∈ Loc.Z1 fr χ i →
        Gal.val (c j) (emb ∘ y) = emb (Λ (y ∘ decAt B (fr.base i)) ⟨j, m⟩) := fun j m y z => by
      refine Eq.trans ?_ (congrArg emb (he ⟨j, m⟩ _ z))
      rw [hc j m, Gal.val, Gal.val, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
      exact Finsupp.sum_congr fun _ _ => (map_mul emb _ _).symm
    refine ⟨c, (hQ i c).2 fun j m => ⟨fun g s => ?_, fun y s => ?_, (o (Pi.single ⟨j, m⟩ 1)).imp fun y s => ⟨s.1, fun l n => ?_⟩⟩⟩
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (hc j m ▸ s))
      exact Subtype.prop _
    · rw [v j m y ((k _).1 s).1, ((k _).1 s).2]; exact map_zero emb
    · have := v l n (y ∘ Loc.inv fr i)
      rw [Loc.inv_comp, s.2] at this
      exact (this s.1).congr_left.trans (by simp [Pi.single_apply])
  have same : ∀ i j, fr.base j = fr.base i → Q j = Q i := fun i j e => by
    ext c; rw [hQ, hQ]; unfold Frame.sub Loc.Z1 Frame.place Frame.H Frame.loc Frame.typ; rw [e]
  have k := fun i => (hQ _ _).1 (Classical.epsilon_spec (p := Q i) (ex i)) i rfl
  exact ⟨fun i => Classical.epsilon (Q i) i, Loc.spans ⟨h.hyp, h.ne_eps, h.gen, fun i => (k i).1, fun i => (k i).2.1⟩
    fun i => (k i).2.2.imp fun y s => ⟨s.1, fun j e => by rw [same i j e]; exact s.2 j e⟩⟩

theorem Frame.Hyp.exists_spans (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (h : fr.Hyp I χ) : ∃ N : ℕ, 0 < N ∧ ∀ ξ : Z.Twist K, IsOfFinOrder ξ →
    (∀ i, ¬ TrivOn (up ξ ^ N) (fr.place i).D) → ∃ c, fr.Spans I (χ * ξ) c := by
  have o := Loc.isOpen_H fr
  have ch := Loc.isChar fr
  have w : ∀ {ξ}, IsOfFinOrder ξ → ∀ i, P.wt (fr.loc (χ * ξ) i) = P.wt (fr.loc χ i) := fun {ξ} f i => funext fun s =>
    (P.wt_mul (o i) (ch χ i) (ch ξ i)).trans (by rw [Loc.wt_fin f, add_zero])
  have one : ∀ i (Q : Z.Twist K → Prop), (∀ a b, P.wt (fr.loc a i) = P.wt (fr.loc b i) → Q a → Q b → Set.EqOn (fr.loc a i) (fr.loc b i) (fr.H i)) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ ξ, IsOfFinOrder ξ → ¬ TrivOn (up ξ ^ n.factorial) (fr.place i).D → ¬ Q (χ * ξ) := fun i Q u => by
    by_cases ex : ∃ ξ, IsOfFinOrder ξ ∧ Q (χ * ξ)
    swap; exact .of_forall fun _ ξ f _ q => ex ⟨ξ, f, q⟩
    obtain ⟨η, f', q'⟩ := ex
    refine (Filter.eventually_ge_atTop (orderOf η)).mono fun n l ξ f nt q => nt fun g m => ?_
    obtain ⟨s, e⟩ := Loc.toLoc_surj fr i ⟨g, m, g.2⟩
    have := u _ _ ((w f i).trans (w f' i).symm) q q' s.2
    rw [Loc.loc_eq, Loc.loc_eq, e] at this
    rw [MonoidHom.pow_apply, up, MonoidHom.comp_apply, ← map_pow, show ξ.toMonoidHom g = η g from mul_left_cancel (a := χ g) this,
      ← ContinuousMonoidHom.pow_apply, orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial f'.orderOf_pos l)]
    exact map_one (Units.map _)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun i =>
    (one i (fun a => Set.EqOn (fr.loc a i) PadicHodge.epsL (fr.H i)) fun _ _ _ a b => a.trans b.symm).and
    ((one i _ fun a b => eqOn_of_bePeriod hp (o i) (ch a i) (ch b i)).and
    (one i (fun a => P.HasBePeriod (fr.H i) (P.ofChar (PadicHodge.epsL / fr.loc a i))) fun a b e u v s m => div_right_injective
      (eqOn_of_bePeriod hp (o i) (Loc.isChar_dual (ch a i)) (Loc.isChar_dual (ch b i)) (funext fun s => by
        have x := fun a => P.wt_mul (s := s) (o i) (Loc.isChar_dual (ch a i)) (ch a i)
        simp only [div_mul_cancel] at x
        linear_combination x b - x a - congrFun e s) u v m)))).exists
  refine ⟨_, n.factorial_pos, fun ξ f nt => ?_⟩
  have g := fun i => And.imp (· ξ f (nt i)) (And.imp (· ξ f (nt i)) (· ξ f (nt i))) (hn i)
  exact Frame.BK.exists_spans (c := 0) hp ht hK ⟨fun i => by rw [w f]; exact h i, fun i => (g i).1,
    fun i => ⟨fun _ e => (g i).2.2 e.1, fun _ e => (g i).2.1 e.1⟩, by simp, by simp⟩

end ArtinSoluble.C.Mix
