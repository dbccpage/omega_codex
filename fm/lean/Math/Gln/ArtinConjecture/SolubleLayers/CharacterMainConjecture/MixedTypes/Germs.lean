import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {M κ ι : Type} [CommGroup M] [Field κ]

theorem above_conn_subset : above p t.conn ⊆ pPlaces p := by
  rintro _ ⟨v, hv, g, -, rfl⟩
  exact (Place.Aux.char_smul _ _).trans (by rw [Place.ofQ, Place.char_ofSeq, Z.char_of_mem_placesOf hv]; rfl)

theorem above_conn_stable (h : t.Good) (hK : t.Over K) : IsStable K.toSubgroup (above p t.conn) := by
  rintro a ha _ ⟨v, hv, g, hg, rfl⟩
  refine ⟨toAbsoluteGalois p a • v, Z.smul_mem_placesOf hv fun x => (h.mul_mem _ _ (inv_mem (hK a ha))).2, a * g * (ofAbsGaloisRat p (toAbsoluteGalois p a))⁻¹, by simp [hg], ?_⟩
  rw [← Place.ofAbsGaloisRat_smul_ofQ, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

theorem nT_one_eq_nPrimes : nT t T (1 : K.toSubgroup →* M) = nPrimes K (etale t T) := by
  unfold nT; congr 1; ext; simp [TrivOn]

theorem nT_eq_of_ker_eq {χ χ' : K.toSubgroup →* M} (h : ∀ g, χ' g = 1 ↔ χ g = 1) : nT t T χ' = nT t T χ := by
  simp only [nT, TrivOn, h]

open Classical in
theorem nT_union_prime (hT : IsLevel K T) (hw : w ∉ T) (χ : K.toSubgroup →* M) :
    nT t (T ∪ w.prime K) χ = (if TrivOn χ w.D then 1 else 0) + nT t T χ := by
  unfold nT nPrimes
  split_ifs with h
  · rw [add_comm, ← Set.ncard_insert_of_notMem (a := w.prime K) _ (finite_primes hT.toIsPrimeSet fun _ h => h.1.1)]
    · congr 1; ext P; constructor
      · rintro ⟨v, ⟨⟨a | a, b⟩, c⟩, rfl⟩
        exacts [.inr ⟨v, ⟨⟨a, b⟩, c⟩, rfl⟩, .inl (Place.prime_eq_of_mem a)]
      · rintro (rfl | ⟨v, ⟨⟨a, b⟩, c⟩, rfl⟩)
        exacts [⟨w, ⟨⟨.inr (w.mem_prime_self _), fun h => hw (hT.pPlaces_subset (above_conn_subset h))⟩, h⟩, rfl⟩, ⟨v, ⟨⟨.inl a, b⟩, c⟩, rfl⟩]
    · rintro ⟨v, hv, e⟩
      exact hw (System.prime_subset hT.stable hv.1.1 (e ▸ w.mem_prime_self _))
  · rw [zero_add]; congr 2; ext v
    exact ⟨fun a => ⟨⟨a.1.1.resolve_right fun b => h (a.2.of_mem (mem_prime_comm b)), a.1.2⟩, a.2⟩, fun a => ⟨⟨.inl a.1.1, a.1.2⟩, a.2⟩⟩

theorem sum_trivialZeros_le (good : t.Good) (hK : t.Over K) (hT : IsLevel K T) (hL : L.toSubgroup ≤ K.toSubgroup) (χ : L.toSubgroup →* κˣ) (s : Finset ι)
    (ν : ι → K.toSubgroup →* κˣ) (inj : Set.InjOn ν s) (hν : ∀ i g, ν i (Subgroup.inclusion hL g) = χ g) :
    ∑ i ∈ s, nT t T (ν i) ≤ nT t T χ := by
  classical
  have : Nonempty (Place p) := ⟨B.place 1⟩
  let I := fun i : s => Place.prime K.toSubgroup '' {w ∈ etale t T | TrivOn (ν i) w.D}
  let J := Place.prime L.toSubgroup '' {w ∈ etale t T | TrivOn χ w.D}
  have : ∀ i, Fintype (I i) := fun i => (finite_primes hT.toIsPrimeSet fun _ h => h.1.1).fintype
  have : Fintype J := (finite_primes (hT.mono hL).toIsPrimeSet fun _ h => h.1.1).fintype
  obtain ⟨r, hr⟩ : ∃ r : Set (Place p) → Place p, ∀ K (w : Place p), r (w.prime K) ∈ w.prime K :=
    ⟨fun P => Classical.epsilon (· ∈ P), fun K w => Classical.epsilon_spec (p := (· ∈ w.prime K)) ⟨w, w.mem_prime_self K⟩⟩
  choose σ hσ eσ using fun w => mem_prime_comm (hr K w)
  have li : LinearIndependent κ fun (a : Σ i, I i) (j : J) =>
      (if (r j).prime K = a.2.1 then 1 else 0) * (ν a.1 ⟨_, hσ (r j)⟩ : κ) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rintro ⟨i₀, P⟩
    obtain ⟨w, ⟨hw, ht⟩, hP⟩ := P.2
    have ded := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K.toSubgroup κ).comp
      (fun i : s => (Units.coeHom κ).comp (ν i)) fun i j h =>
        Subtype.ext (inj i.2 j.2 (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun h g))))
      (fun i => ∑ P' : I i, if w.prime K = P'.1 then c ⟨i, P'⟩ else 0) ?_ i₀
    · simpa [hP, Subtype.val_inj] using ded
    ext g
    set w₀ := r (w.prime K)
    have m : ∀ x ∈ K.toSubgroup, x • w₀ ∈ w.prime K := fun x hx => Place.prime_eq_of_mem (hr K w) ▸ ⟨x, hx, rfl⟩
    have hJ : ((g : 𝔾 p) • w₀).prime L ∈ J := by
      refine ⟨_, ⟨⟨System.prime_subset hT.stable hw.1 (m g g.2), fun h => hw.2 ?_⟩, fun x hx => ?_⟩, rfl⟩
      · exact System.prime_subset (above_conn_stable good hK) h (mem_prime_comm (m g g.2))
      · rw [← hν i₀]; exact ht.of_mem (m g g.2) _ hx
    obtain ⟨h, hh, e⟩ := hr L ((g : 𝔾 p) • w₀)
    rw [← mul_smul] at e
    have e' := Place.prime_eq_of_mem (m (h * g) (mul_mem (hL hh) g.2))
    have key := congrFun hc ⟨_, hJ⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← e, e', Pi.zero_apply, Fintype.sum_sigma] at key ⊢
    refine (mul_eq_zero.1 (Eq.trans ?_ key)).resolve_right (χ ⟨h, hh⟩).ne_zero
    simp only [sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun P' _ => ?_
    split_ifs with hP'
    · obtain ⟨w', ⟨-, ht'⟩, e3⟩ := P'.2
      have := ht'.of_mem (v := w₀) (by rw [e3, ← hP']; exact hr _ _)
        ((Subgroup.inclusion hL ⟨h, hh⟩ * g)⁻¹ * ⟨_, hσ ((h * g) • w₀)⟩) (Place.mem_D.2 (by
          have := eσ ((h * g) • w₀)
          rw [e'] at this
          change ((h * g)⁻¹ * σ _) • w₀ = w₀
          rw [mul_smul, this, inv_smul_smul]))
      rw [map_mul, map_inv, inv_mul_eq_one, map_mul, hν] at this
      simp [← this]; ring
    · simp
  have := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at this
  simp only [← Nat.card_eq_fintype_card] at this
  rw [← sum_coe_sort]; exact this


theorem comp_mem {X l} (hL : L.toSubgroup ≤ K.toSubgroup) (k : S ⊆ T) (h : l ∈ DirectionsTrivialOn K S X) : l.comp (Cl.map hL k) ∈ DirectionsTrivialOn L T X :=
  fun w hw g hg => by simpa using h w hw (Subgroup.inclusion hL g) hg

theorem dir_mono (hL : L.toSubgroup ≤ K.toSubgroup) (k : S ⊆ T) : (∃ l ∈ V t K S, l ≠ 1) → ∃ l ∈ V t L T, l ≠ 1 := fun ⟨l, h, n⟩ =>
  ⟨_, comp_mem hL k h, fun e => n (DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun g => by
    obtain ⟨m, m0, -, hm⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (g : 𝔾 p)
    have : l (toCl _ S (g ^ m)) = 1 := (congrArg l (map_toCl hL k ⟨_, hm⟩)).symm.trans (DFunLike.congr_fun e _)
    rw [map_pow, map_pow] at this
    exact (pow_eq_one_iff_left m0.ne').1 this))⟩

variable {χ ψ : K.toSubgroup →* (𝕌 p)ˣ} {f g f' g' : Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧} {a b : (PolyFn (𝕌 p) (V t K T))⟦X⟧}
  {n : ℕ} {r : 𝕌 p} {F F' : Germs p}

theorem at_of (h : At t S χ) (c : IsCh T ψ) (k : S ⊆ T) : At t T ψ := ⟨c, h.le, h.et.mono (Set.diff_subset_diff_left k)⟩

theorem lev_mono (h : Mix.Lev t S χ) (hT : IsLevel K T) (k : S ⊆ T) (d : ∀ w ∈ T \ S, w.IsDeep K) : Mix.Lev t T χ :=
  ⟨at_of h.toAt (h.toIsCh.mono hT k) k, fun w a e => by by_cases b : w ∈ S; exacts [h.deep w ⟨b, a.2⟩ e, d w ⟨a.1, b⟩], dir_mono le_rfl k h.dir⟩

variable (a f) in
def Rep : Prop := ∀ l : V t K T, PowerSeries.map (PolyFn.ev l).toRingHom a = f l

theorem rep_gm (hF : IsGerms t F) (h : At t T χ) : Rep (F K T χ) (gm t (F K T χ)) :=
  Classical.epsilon_spec (p := Rep (F K T χ)) ⟨PowerSeries.mk fun n => PolyFn.mk _ (hF.poly h n), fun l => by ext; simp⟩

theorem Rep.prod (s : Finset ι) {a : ι → (PolyFn (𝕌 p) (V t K T))⟦X⟧} {f : ι → _} (h : ∀ i, Rep (f i) (a i)) :
    Rep (fun l => ∏ i ∈ s, f i l) (∏ i ∈ s, a i) := fun l => by rw [map_prod]; exact prod_congr rfl fun i _ => h i l

theorem Rep.lead (h : Rep f a) {d} (k : Lead n a d) (l : V t K T) : Lead n (f l) (PolyFn.ev l d) := h l ▸ lead_map (PolyFn.ev l).toRingHom k

def Rel (t : Typ B) (n : ℕ) (r : 𝕌 p) (f g : Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧) : Prop :=
  ∀ l ∈ V t K T, ∃ c, Lead n (f l) (r * c) ∧ Lead n (g l) c

theorem Rep.generic (h : Rep f a) (k : Rep g b) {e : PolyFn (𝕌 p) (V t K T)} (he : e ≠ 0)
    (H : ∀ l : V t K T, PolyFn.ev l e ≠ 0 → ∃ c, Lead n (f l) (r * c) ∧ Lead n (g l) c) :
    ∃ d, Lead n a (algebraMap _ _ r * d) ∧ Lead n b d := by
  have ext : ∀ x y, (∀ l, PolyFn.ev l e ≠ 0 → PolyFn.ev l x = PolyFn.ev l y) → x = y := fun x y h =>
    mul_left_cancel₀ he (PolyFn.ext fun l => by rw [map_mul, map_mul, mul_eq_mul_left_iff, or_iff_not_imp_right]; exact h l)
  simp only [← h _, ← k _, lead_iff, coeff_map] at H
  choose c h1 h2 using H
  refine ⟨coeff n b, lead_iff.2 ⟨fun i hi => ext _ _ fun l hl => ((h1 l hl).1 i hi).trans (map_zero _).symm, ext _ _ fun l hl => (h1 l hl).2.trans ?_⟩,
    lead_iff.2 ⟨fun i hi => ext _ _ fun l hl => ((h2 l hl).1 i hi).trans (map_zero _).symm, rfl⟩⟩
  rw [← (h2 l hl).2]; simp

theorem Rep.rel (h : Rep f a) (k : Rep g b) : Rel t n r f g ↔ ∃ d, Lead n a (algebraMap _ _ r * d) ∧ Lead n b d :=
  ⟨fun H => h.generic k one_ne_zero fun l _ => H l l.2, fun ⟨d, x, y⟩ l hl => ⟨_, by simpa using h.lead x ⟨l, hl⟩, k.lead y ⟨l, hl⟩⟩⟩

theorem ne_of_norm (h : ‖r‖ = 1) : r ≠ 0 := fun e => by simp [e] at h

theorem sim_symm : Sim t f g → Sim t g f := fun ⟨u, n, h⟩ => ⟨u⁻¹, by simp [n], fun l hl => by
  obtain ⟨q, rfl, e⟩ := h l hl
  exact ⟨q⁻¹, by simp, by rw [e, ← mul_assoc, PowerSeries.inv_mul_cancel _ (ne_of_norm n), one_mul]⟩⟩

theorem sim_refl : Sim t f f := ⟨1, norm_one, fun _ _ => ⟨1, by simp⟩⟩

theorem Rel.sim (h : Rel t n r f g) : Sim t f' f → Sim t g' g → ∃ r', ‖r'‖ = ‖r‖ ∧ Rel t n r' f' g' := fun ⟨u, nu, a⟩ ⟨v, nv, b⟩ =>
  ⟨u * r / v, by simp [nu, nv], fun l hl => by
    obtain ⟨c, h1, h2⟩ := h l hl
    obtain ⟨q, rfl, e⟩ := a l hl
    obtain ⟨q', rfl, e'⟩ := b l hl
    have := ne_of_norm nv
    refine ⟨constantCoeff q' * c, ?_, by simpa [e'] using (Lead.zero q').mul h2⟩
    convert (Lead.zero q).mul h1 using 1 <;> first | omega | field_simp⟩

def co (g : Cl K.toSubgroup T) : PolyFn (𝕌 p) (V t K T) :=
  PolyFn.lin ⟨fun l => Z.ofZp p (l.1 g).toAdd, fun a b => map_add (Z.ofZp p) _ _⟩

open Classical in
theorem step_prod (hF : IsGerms t F) (s : Finset ι) {χ : ι → K.toSubgroup →* (𝕌 p)ˣ} (h : ∀ i, At t S (χ i)) (hw : w ∉ S)
    {φ : K.toSubgroup} (hφ : w.IsFrob K φ) : ∃ u ≠ 0, ‖u‖ = ∏ i ∈ s, ‖if χ i φ = 1 then -1 else 1 - (χ i φ : 𝕌 p)‖ ∧ ∀ l : V t K S, ∃ q,
      Lead (∑ i ∈ s, if χ i φ = 1 then 1 else 0) q (u * PolyFn.ev l (co (toCl _ S φ)) ^ ∑ i ∈ s, if χ i φ = 1 then 1 else 0) ∧
      ∏ i ∈ s, F K (S ∪ w.prime K) (χ i) (l.1.comp (Cl.map le_rfl Set.subset_union_left)) = q * ∏ i ∈ s, F K S (χ i) l := by
  choose u nu q hq e using fun i => hF.norm (h i) w hw φ hφ
  refine ⟨∏ i ∈ s, u i * if χ i φ = 1 then -1 else 1 - (χ i φ : 𝕌 p), prod_ne_zero_iff.2 fun i _ => mul_ne_zero (ne_of_norm (nu i)) ?_,
    by simp only [norm_prod, norm_mul, nu, one_mul], fun l => ⟨_, ?_, (prod_congr rfl fun i _ => (e i l l.2).trans (mul_assoc _ _ _).symm).trans prod_mul_distrib⟩⟩
  · split_ifs with c; exacts [by simp, sub_ne_zero.2 fun e => c (Units.ext e.symm)]
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine Lead.prod s fun i _ => ?_
  rw [mul_assoc, ← hq i l l.2, mul_comm (q _ _ _), mul_comm (constantCoeff _)]
  rw [← add_zero (ite _ 1 0)]
  with_reducible refine Lead.mul ?_ (.zero _)
  split_ifs with c <;> simp [lead_iff, c, co, binomialSeries_coeff, -coeff_zero_eq_constantCoeff]

theorem steps_prod (c : Steps t K S T) (hF : IsGerms t F) (hF' : IsGerms t F') (s : Finset ι) {χ ψ : ι → K.toSubgroup →* (𝕌 p)ˣ}
    (h : ∀ i, At t S (χ i)) (k : ∀ i, At t S (ψ i)) (e : ∀ i (g : K.toSubgroup), ψ i g = 1 ↔ χ i g = 1) (hr : r ≠ 0)
    (H : Rel t (∑ i ∈ s, nT t T (χ i) + n) r (fun l => ∏ i ∈ s, F K T (χ i) l) fun l => ∏ i ∈ s, F' K T (ψ i) l) :
    ∃ r' ≠ 0, (χ = ψ → ‖r'‖ = ‖r‖) ∧ Rel t (∑ i ∈ s, nT t S (χ i) + n) r' (fun l => ∏ i ∈ s, F K S (χ i) l) fun l => ∏ i ∈ s, F' K S (ψ i) l := by
  classical
  induction c with
  | refl => exact ⟨r, hr, fun _ => rfl, H⟩
  | @step S T w φ m hw hφ hm ne _ ih =>
    have up : ∀ {χ : K.toSubgroup →* (𝕌 p)ˣ}, At t S χ → At t (S ∪ w.prime K) χ := fun h =>
      at_of h (h.toIsCh.mono (h.level.union (w.isPrimeSet_prime _)) Set.subset_union_left) Set.subset_union_left
    obtain ⟨r', r0, nr, H⟩ := ih (fun i => up (h i)) (fun i => up (k i)) H
    obtain ⟨u, u0, nu, hu⟩ := step_prod hF s h hw hφ
    obtain ⟨v, v0, nv, hv⟩ := step_prod hF' s k hw hφ
    have a := Rep.prod s fun i => rep_gm hF (h i)
    have b := Rep.prod s fun i => rep_gm hF' (k i)
    have e' : ∀ i, ψ i φ = 1 ↔ χ i φ = 1 := fun i => e i φ
    simp only [e'] at hv
    simp only [fun i => nT_union_prime (t := t) (h i).level hw (χ i), (h _).toIsCh.trivOn_iff hw hφ, sum_add_distrib, add_assoc] at H
    refine ⟨r' * v / u, by simp [r0, u0, v0], fun e => ?_, (a.rel b).2 (a.generic b (e := co (toCl _ S φ)) (fun z => ne ?_) fun l x0 => ?_)⟩
    · subst e; rw [norm_div, norm_mul, nv, ← nu, nr rfl]; simp [u0]
    · exact (map_eq_zero_iff _ (padic_injective (Z.ofZp p))).1 
        (show Z.ofZp p (m (toCl _ S φ)).toAdd = 0 by simpa [co] using congrArg (PolyFn.ev (⟨m, hm⟩ : V t K S)) z)
    obtain ⟨c, h1, h2⟩ := H _ (comp_mem le_rfl Set.subset_union_left l.2)
    obtain ⟨q, lq, eq⟩ := hu l
    obtain ⟨q', lq', eq'⟩ := hv l
    simp only [eq] at h1; simp only [eq'] at h2
    obtain ⟨d, k1, e1⟩ := lead_cancel lq (mul_ne_zero u0 (pow_ne_zero _ x0)) h1
    obtain ⟨d', k2, rfl⟩ := lead_cancel lq' (mul_ne_zero v0 (pow_ne_zero _ x0)) h2
    have : ∀ x : 𝕌 p, x ≠ 0 → r' * (v * x * d') = u * x * d → r' * v / u * d' = d := fun x x0 e =>
      mul_left_cancel₀ (mul_ne_zero u0 x0) (by rw [← e]; field_simp)
    exact ⟨d', this _ (pow_ne_zero _ x0) e1 ▸ k1, k2⟩

theorem steps_rel (c : Steps t K S T) (hF : IsGerms t F) (hF' : IsGerms t F') (h : At t S χ) (k : At t S ψ) (e : ∀ g, ψ g = 1 ↔ χ g = 1)
    (hr : r ≠ 0) (H : Rel t (nT t T χ + n) r (F K T χ) (F' K T ψ)) : ∃ r ≠ 0, Rel t (nT t S χ + n) r (F K S χ) (F' K S ψ) := by
  have := steps_prod (n := n) c hF hF' {()} (fun _ => h) (fun _ => k) (fun _ => e) hr
  simp only [prod_singleton, sum_singleton] at this
  exact (this H).imp fun _ h => ⟨h.1, h.2.2⟩

theorem steps_order (c : Steps t K S T) (hF : IsGerms t F) (h : At t S χ) (k : At t T χ) (H : ∃ l ∈ V t K S, ¬ X ^ (nT t S χ + n) ∣ F K S χ l) :
    (gm t (F K T χ)).order < (nT t T χ + n : ℕ) := order_lt fun ⟨q, e⟩ => by
  obtain ⟨l, hl, H⟩ := H
  have ld : Lead _ _ _ := ⟨q, e, rfl⟩
  obtain ⟨r, -, R⟩ := steps_rel c hF hF h h (fun _ => .rfl) one_ne_zero (((rep_gm hF k).rel (rep_gm hF k)).2 ⟨_, by rwa [map_one, one_mul], ld⟩)
  obtain ⟨_, -, q, e, -⟩ := R l hl
  exact H ⟨q, e⟩

def Homog (n : ℕ) (d : PolyFn (𝕌 p) (V t K T)) : Prop := ∀ l, PolyFn.ev (l * l) d = 2 ^ n * PolyFn.ev l d

theorem homog (hF : IsGerms t F) (h : At t T χ) {d} (k : Lead n (gm t (F K T χ)) d) : Homog n d :=
  fun l => ((rep_gm hF h).lead k (l * l)).unique (hF.double h l l.2 n _ ((rep_gm hF h).lead k l))

theorem assoc_iff {c d : PolyFn (𝕌 p) (V t K T)} : Associated c d ↔ ∃ r : 𝕌 p, r ≠ 0 ∧ c = algebraMap _ _ r * d :=
  ⟨fun h => h.symm.elim fun u e => (PolyFn.eq_of_isUnit u.isUnit).imp fun r k => ⟨k.1, by rw [← e, k.2, mul_comm]⟩,
    fun ⟨_, h, e⟩ => e ▸ associated_unit_mul_left _ _ (h.isUnit.map _)⟩

theorem Homog.eq {m} {c d : PolyFn (𝕌 p) (V t K T)} (h : Homog n c) (k : Homog m d) (e : Associated c d) (hd : d ≠ 0) : n = m := by
  obtain ⟨r, r0, rfl⟩ := assoc_iff.1 e
  obtain ⟨l, hl⟩ := not_forall.1 (mt PolyFn.ext hd)
  have := h l
  simp only [map_mul, k l, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_zero] at this hl
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective (R := 𝕌 p) (mul_right_cancel₀ (mul_ne_zero r0 hl) (by push_cast; linear_combination -this)))

end ArtinSoluble.C.Mix.Wt0
