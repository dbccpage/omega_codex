import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence

noncomputable section
namespace FormsAsCovers.Powers.Vol
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Grand.Variety.Cover hiding ex_narrow
open Grand.Volume (Counter Monos single)
open scoped Pointwise Grand.Volume

variable {K F E I α : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒}
  {Y : Numbers E d} {H Q : Val E → ℝ} (c : Cover 𝓜 Y) {Λ θ : ℝ} {W : I → Finset F}

local notation "ι" => emb F c.G

theorem vol_smul (Y : Numbers E d) (q : IsPolytope Q) (t : ℚ) : Volume.vol Y ((t : ℝ) • Q) = t ^ d * Volume.vol Y Q := by
  rw [Volume.vol, Chow.of_ratCast_smul q.toric, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]; rfl

theorem ex_narrow (z : 0 < Λ) {s : Finset E} {A S} (q : IsPolytope Q) (w : 𝓜.Fills W (Toric.points Q)) {t : Set (E × F)} (f : t.Finite) (a : c.Graded A (Toric.points Q) S) (l : ∀ p ∈ t, {p.1} + S ⊆ s) (n : s.Nonempty)
    (h : ∀ᶠ j : Term F I in c.𝔏, excess K (j.κ * Λ) (tens (tens ((fun p => ev (c.u p.1 j.n) * od p.2) '' t) (W j.n)) j.P) (tens (tens 1 (W j.n)) j.P) ≤ θ) :
    c.ex (s.card * Λ) (fun n => tens (od '' ((fun p => c.x p.1 * ι p.2) '' t)) (A n)) (fun n => tens 1 (c.std s W n)) ≤ θ := by
  have := f.fintype
  refine (c.ex_triangle _ (fun n => tens (ι '' ((fun p => ev (c.u p.1 n) * od p.2) '' t)) (c.std s W n)) _).trans ((add_le_add ?_ ?_).trans (zero_add θ).le)
  · refine (c.ex_le_sum (fun (p : t) n => (ev (od (ι p.1.2)) * ·) '' (c.x '' {p.1.1} * tens (ι '' (1 : I → Finset F) n) (A n))) fun n => tens_subset.2 ?_).trans
      (Finset.sum_nonpos fun p _ => ?_)
    · rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩ z i
      exact mem_iUnion.2 ⟨⟨p, m⟩, _, mul_mem_mul ⟨_, rfl, rfl⟩ (mul_mem_tens ⟨1, by simp, rfl⟩ i), by simp [mul_assoc, (c.commute_x ..).left_comm]⟩
    refine (c.ex_mono le_rfl le_rfl fun n => ?_).trans <| (c.ex_lmul ..).trans <|
      ((((c.graded_emb Monos.Fills.one.1).tens a).x_mul (finite_singleton p.1.1)).mono le_rfl (by simp) (by simpa using l p p.2)).ex_le
        ((c.full_std s q w).tens (a := fun n => ev (c.u p.1.1 n)) (mono_move (c.mono p.1.1) _)) (by positivity)
    refine image_subset_iff.2 (tens_subset.2 ?_)
    rintro _ rfl z i
    exact mem_tens.2 ⟨_, ⟨_, ⟨p, p.2, rfl⟩, rfl⟩, z, i, by simp [(commute_evenEmbedding_oddEmbedding (c.u ..) _).eq, mul_assoc]⟩
  refine le_of_tendsto (c.tendsto_ex ..) (h.mono fun j => le_trans ?_)
  rw [mul_comm _ Λ, ← mul_assoc, std, excess_comm, ← excess_assoc, excess_middle, excess_comm, ← excess_assoc, excess_comm]
  exact (excess_tens_card ..).trans (le_trans (by simp [image_tens, singleton_one]) (c.excess_emb_le ..))

variable {c}

def Absorbs (σ : c.Sizes) (δ : ℝ) (Q : Val E → ℝ) (Λ ε : ℝ) : Prop := ∃ W, 𝓜.Fills W (Toric.points (Q + Q)) ∧ ∀ Z : I → Set F, (∀ n, (Z n).Finite) →
  (∀ᶠ n in 𝒰, σ.Tiny δ (Z n)) → ∀ᶠ j in c.𝔏.toFilter, excess K (j.κ * Λ) (tens (tens (Z j.n) (W j.n)) j.P) (tens (tens 1 (W j.n)) j.P) ≤ ε / 2

theorem Absorbs.of_tail {σ : c.Sizes} {δ ε a : ℝ} (q : IsPolytope Q) (w : 𝓜.Fills W (Toric.points (Q + Q))) (p : 0 < Λ) (z : 0 < a) (big : Volume.vol Y (Q + Q) ≤ Λ * a)
    (h : ∀ Z : I → Finset F, (∀ᶠ n in 𝒰, σ.Tiny δ (Z n)) → (a + 1) * 𝓒.tail (familyProduct 1 W ⊔ familyProduct Z W) (Λ * a) < Volume.vol Y (Q + Q) / Λ + ε / 2) : Absorbs σ δ Q Λ ε := by
  refine ⟨W, w, fun Z f t => ?_⟩
  lift Z to I → Finset F using f
  have r := mul_pos p z
  have e : a * 𝓒.tail (familyProduct 1 W) (Λ * a) = Volume.vol Y (Q + Q) / Λ := by
    obtain ⟨g, h, -, e⟩ := exists_familyProduct 1 W
    rw [e, show g • (1 : I → Finset F) = 1 from funext fun n => Volume.copy_eq (by simp), one_mul, 𝓒.tail_copy r, ← min_eq_left big, ← c.hasMult (q.add q) w _ r]
    field_simp
  filter_upwards [(((c.reads (familyProduct 1 W ⊔ familyProduct Z W) r).const_mul (a + 1)).sub ((c.reads (familyProduct 1 W) r).const_mul a)).eventually_le_const (u := ε / 2)
    (by linarith [h Z t])] with j l
  exact (le_sub_iff_add_le.2 (excess_add_le (mul_pos (Nat.cast_pos.2 j.pos) p) z ..)).trans (by simpa [union_tens, mul_assoc] using l)

set_option maxHeartbeats 1000000 in
theorem exists_cover [Countable I] [Countable α] [Module.Finite ℚ E] (σ : c.Sizes) (A : α → Set (E × F)) (poly : IsPolytope H)
    (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G) (big : 0 < Volume.vol Y H) {u : E → I → F} (mono : ∀ φ, 𝓜.Mono φ (u φ))
    {good : ℕ → Set (E × F) → Prop}
    (shape : ∀ m, ∃ δ > 0, ∀ s : Finset E, ∀ᶠ n in 𝒰, ∀ R, σ.Tiny δ R → good m (image2 (fun φ r => (φ, ev (c.u (-φ) n) * od r)) s R)) :
    ∃ X : Variety K E d, X.numbers = Y ∧ X.H = H ∧ ∃ _ : Consts F X.F, (X.Covers 𝒰 u ∧ Receives F c.x X.x ∧ IsEven X.toPads ∧ ∀ m, ∀ᶠ i in late, Shaped X.x (good m) (X.base i)) ∧
      ∀ Q (t δ : ℚ) (σ' : c.Sizes) s, IsPolytope Q → 0 < t → (t : ℝ) • H ≤ Q → 0 < δ →
      0 < s → Absorbs σ' s Q (Volume.vol Y Q) δ → 
        (∀ a, (A a).Finite → (∀ᶠ n in 𝒰, σ'.Tiny s ((fun p => ev (c.u p.1 n) * od p.2) '' A a)) → IsNarrow X.toPads Q δ (term X.x '' A a)) ∧
        ∀ (n e C : ℕ) W, 𝓜.Fills W (Toric.points ((n : ℝ) • Q + Q + Q)) → (∀ᶠ j in c.𝔏.toFilter, ∃ μ ≥ 1, ∃ R : Ray K F e μ (δ / 3), σ'.Tiny (s / 3) R.prod ∧
          excess K (C * μ) (tens (tens (W j.n) j.P) R.prod) ∅ ≤ δ / 3) →
            HasGrowth X.toPads Q n δ (2 * Module.finrank ℚ E + e) (2 * 8 ^ Module.finrank ℚ E * C : ℕ) := by
  classical
  have graded (N) : σ.Narrow 1 N → N ⊆ range c.x * range ι := fun ⟨g, _, _, s, _⟩ y m => by
    obtain ⟨p, -, e⟩ := s ⟨y, m, rfl⟩
    refine ⟨_, ⟨p.1, rfl⟩, _, ⟨g⁻¹ • p.2, rfl⟩, MulAction.injective g (.trans ?_ e)⟩
    simp only [smul_mul', c.scalar, ← map_smul ι, smul_inv_smul]
  have quot (φ) (δ) (p : δ > 0) : ∀ᶠ i in 𝒰, σ.Narrow δ {c.x (-φ) * ι (u φ i)} :=
    (σ.cauchy (finite_singleton (-φ, u φ)) (by simpa using mono φ) p).mono fun i h => ⟨1, {(-φ, u φ i)}, finite_singleton _, by simp, by simpa using h⟩
  have pos : 0 ≤ H := fun G => let ⟨_, p, h⟩ := absorbs 0; nonneg_of_mul_nonneg_right (by simpa using h G) p
  obtain ⟨Z, fills, tiny⟩ := σ.narrow poly pos
  choose g mem using exists_grid (E := E)
  have thin (m : ℕ) : IsPolytope (((m : ℚ) + 1)⁻¹ • H) := poly.smul (by positivity)
  replace mem φ : ∀ᶠ s in atTop, φ ∈ (g s).group := (eventually_ge_atTop {φ}).mono fun s l => mem s φ (by simpa using l)
  have fine (m : ℕ) Q : ∀ᶠ s in atTop, ∀ ψ ∈ Toric.points Q, ∃ φ ∈ Toric.points Q, φ ∈ (g s).group ∧ ψ - φ ∈ Toric.points (((m : ℚ) + 1)⁻¹ • H) := by
    obtain ⟨t, sub, h⟩ := exists_cover_of absorbs Q (Nat.one_div_pos_of_nat (n := m))
    filter_upwards [t.eventually_all.2 fun φ _ => mem φ] with s i ψ j
    exact (h ψ j).imp fun φ h => ⟨sub φ h.1, i φ h.1, fun G => by simpa [Rat.smul_def] using h.2 G⟩
  obtain ⟨ℱ, iff⟩ : ∃ ℱ : Filter (ℕ × Finset E × ℕ × Term F I), ∀ p : _ → Prop,
      (∀ᶠ j in ℱ, p j) ↔ ∀ᶠ m in atTop, ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∀ᶠ j in c.𝔏.toFilter, p (m, s, J, j) := ⟨atTop.curry (atTop.curry (atTop.curry c.𝔏)), fun _ => .rfl⟩
  have : ℱ.NeBot := ⟨fun e => by simpa only [eventually_const] using (iff fun _ => False).1 (by simp [e])⟩
  have z s J := (g s).card_pos J
  have low {t : ℚ} {Q} (q : 0 < t) (h : (t : ℝ) • H ≤ Q) : ∀ᶠ m : ℕ in atTop, ((m : ℚ) + 1)⁻¹ • H ≤ Q :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (Rat.cast_pos.2 q)).mono fun m l => h.trans' fun G => by
      simpa [Rat.smul_def] using mul_le_mul_of_nonneg_right l (pos G)
  have defect {Q Λ ε δ N} {t : ℚ} {σ' : c.Sizes} (one : IsPolytope Q) (q : 0 < t) (above : (t : ℝ) • H ≤ Q) (z' : 0 < Λ) (p : 0 < ε) : Absorbs σ' δ Q Λ ε → σ'.Narrow δ N →
      ∀ᶠ j in ℱ, excess K ((j.2.2.2.κ * ((g j.2.1).box j.2.2.1).card : ℕ) * Λ)
        (Variety.tens N (padOf c.x (g j.2.1).group (Variety.tens (c.std ((g j.2.1).box j.2.2.1) (Z j.1) j.2.2.2.n) (ι '' j.2.2.2.P)) Q))
        (od '' (padOf c.x (g j.2.1).group (Variety.tens (c.std ((g j.2.1).box j.2.2.1) (Z j.1) j.2.2.2.n) (ι '' j.2.2.2.P)) (Q + Q))) ≤ ε := by
    rintro ⟨W, f, h⟩ ⟨γ, T, fin, sub, tiny⟩
    have two := one.add one
    replace tiny := h (fun n => (fun p : E × F => ev (c.u p.1 n) * od p.2) '' T) (fun _ => fin.image _) tiny
    simp only [iff, padOf_tens, Nat.cast_mul, mul_assoc]
    filter_upwards [low q above] with m le
    filter_upwards [fine m (Q + Q), fin.eventually_all.2 fun p _ => mem p.1] with s fine mem
    obtain ⟨a, sa⟩ := (g s).exists_box Q
    obtain ⟨b, sb⟩ := (g s).exists_box (Q + Q)
    obtain ⟨e, se⟩ := (fin.eventually_all.2 fun p i => (g s).mem (mem p i)).exists
    have lim := (g s).tendsto (e + (a + b)) b
    refine eventually_of_add b ((((lim.mul_const (ε / 2)).add ((lim.sub ((g s).tendsto 0 b)).mul_const (Volume.vol Y (Q + Q) / Λ))).eventually_lt_const
      (u := ε) (by simpa)).mono fun J l => ?_)
    simp only [zero_add J, add_assoc] at l
    have x := ex_narrow c z' (s := (g s).box (e + (a + (b + J)))) two f fin ((graded_pad (thin m) one (fills m).1 sa (b + J)).mono le_rfl
      (fun φ i G => (i G).trans (add_le_add le_rfl (le G))) subset_rfl)
      (fun p i => (add_subset_add_right (by simpa using se p i)).trans ((g s).add_subset ..)) (Finset.card_pos.1 (Nat.cast_pos.1 (z s _))) tiny
    have inner : (g s).box J ⊆ (g s).box (e + (a + (b + J))) := (g s).mono (by omega)
    have ratio := (one_le_div (z s (b + J))).2 (Nat.cast_le.2 (Finset.card_le_card ((g s).mono (by omega : b + J ≤ e + (a + (b + J))))))
    generalize (g s).box (e + (a + (b + J))) = S at *
    refine ((c.tendsto_ex (((g s).box (b + J)).card * Λ) (fun n => Variety.tens (od '' ((fun p => c.x p.1 * ι p.2) '' T)) (c.pad (g s) (b + J) (Z m) Q n))
      fun n => Variety.tens 1 (c.pad (g s) (b + J) (Z m) (Q + Q) n)).eventually_le_const (lt_of_le_of_lt ?_ l)).mono fun j => le_trans ?_
    · refine (c.ex_triangle _ (fun n => Variety.tens 1 (c.std S W n)) _).trans (add_le_add ?_ ?_)
      · grw [c.ex_le_mul ratio, mul_right_comm _ Λ, mul_div_cancel₀ _ (z ..).ne', x]
      rw [← sub_div, div_mul_div_comm, le_div_iff₀' (mul_pos (z ..) z'), ← Finset.cast_card_sdiff inner]
      exact c.ex_boundary two f (full_pad (thin m) two (fills m) sb fine J).one_tens (mul_pos (z ..) z')
    obtain ⟨γ', e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (fin.image fun p => c.x p.1 * ι p.2).countable
    grw [← excess_tens_copy γ, sub, excess_assoc, one_tens, image_congr (f := od) e, excess_tens_copy]; rfl
  have growth {Q W s e C δ} {t : ℚ} {σ' : c.Sizes} {n : ℕ} (one : IsPolytope Q) (t0 : 0 < t) (above : (t : ℝ) • H ≤ Q) (big : 0 < Volume.vol Y Q) (q : 0 < s) (p : 0 < δ)
      (C0 : 0 ≤ C) (f : 𝓜.Fills W (Toric.points ((n : ℝ) • Q + Q + Q))) (rays : ∀ᶠ j in c.𝔏.toFilter, ∃ μ ≥ 1, ∃ R : Ray K F e μ (δ / 3), σ'.Tiny (s / 3) R.prod ∧
        excess K (C * μ) (tens (tens (W j.n) j.P) R.prod) ∅ ≤ δ / 3) : ∀ᶠ j in ℱ, ∃ μ ≥ 1, ∃ R : Ray K c.G (2 * Module.finrank ℚ E + e) μ δ, σ'.Narrow s R.prod ∧
      excess K (2 * 8 ^ Module.finrank ℚ E * C * μ)
        (Variety.tens (padOf c.x (g j.2.1).group (Variety.tens (c.std ((g j.2.1).box j.2.2.1) (Z j.1) j.2.2.2.n) (ι '' j.2.2.2.P)) ((n : ℝ) • Q)) R.prod) ∅ ≤ δ := by
    have wide : IsPolytope ((n : ℝ) • Q + Q + Q) := by fun_prop
    obtain ⟨V, v⟩ := c.fill one
    simp only [iff, padOf_tens]
    refine (low t0 above).mono fun m low => .of_forall fun t => ?_
    obtain ⟨a, sub⟩ := (g t).exists_box ((n : ℝ) • Q)
    filter_upwards [eventually_ge_atTop a] with J le
    obtain ⟨R, mon⟩ := c.exists_ray (g t) J (div_pos p three_pos).le
    refine σ.base (Φ := fun i P => ∃ μ ≥ 1, ∃ R : Ray K c.G _ μ δ, σ'.Narrow s R.prod ∧
      excess K (_ * μ) (Variety.tens (Variety.tens (c.pad (g t) J (Z m) ((n : ℝ) • Q) i) (ι '' P)) R.prod) ∅ ≤ δ) fun P below _ =>
        (c.tendsto.frequently (Eventually.frequently ?_)).eventually
    have gr := (((graded_pad (thin m) (one.natCast_smul n) (fills m).1 sub J).tens (c.graded_emb below)).tens mon.graded).mono (S' := (g t).box (4 * J)) le_rfl subset_rfl
      (by rw [add_zero]; exact ((g t).add_subset ..).trans ((g t).mono (by omega)))
    filter_upwards [rays, c.tendsto.eventually (σ'.eventually_narrow mon q), c.eventually_excess_graded_le_standard wide f one v big gr (by
      rw [add_zero, add_zero, ← Toric.points_add ((one.natCast_smul n).add (thin m)) one]
      exact fun _ i G => (i G).trans (add_le_add (add_le_add le_rfl (low G)) le_rfl)) (half_pos p)]
      with j ⟨μ, l, R', tiny, few⟩ narrow le
    have same (A : Set c.G) : OpHom.id c.G '' A = A := image_id A
    obtain ⟨U, sub⟩ := (R j.n).exists_tens (K := K) R' (.id _) ι (by positivity) (by positivity) p fun a b u v i => by
      rw [same]; exact le_excess_tens c.tower a b u v i
    rw [same] at sub
    refine ⟨_, le_max_left .., U, narrow _ tiny 1 _ (by simpa), (excess_mono ?_ (tens_mono subset_rfl sub) subset_rfl).trans <|
      le_trans (by simpa only [empty_tens] using (excess_assoc (K := K) (F := c.G) _ _ _ ∅ ∅ ∅).ge) ((le (C * μ) R'.prod).trans (by linarith))⟩
    grw [← le_max_right, (g t).card, show 2 * (4 * J) + 1 ≤ 8 * (J + 1) by omega]; push_cast [mul_pow]; linarith
  refine (exists_of_filter A ℱ Y c.scalar poly absorbs ((div_pos_iff_of_pos_right (by positivity)).1 big) (grid := fun j => (g j.2.1).group)
    (fun φ => by simpa only [iff, eventually_const] using mem φ) (fun _ => Grid.finite _)
    (base := fun j => Variety.tens (c.std ((g j.2.1).box j.2.2.1) (Z j.1) j.2.2.2.n) (ι '' j.2.2.2.P))
    (fun _ => finite_tens ((c.graded_std _ (fills _).1).finite _) (toFinite _)) (κ := fun j => j.2.2.2.κ * ((g j.2.1).box j.2.2.1).card)
    (fun _ => mul_pos (Term.pos _) (mod_cast z ..)) (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (mod_cast z ..))
      (by simpa only [tendsto_atTop, iff, eventually_const] using σ.top)) (fun D p Λ q w l => ?_) (fun D p Λ q l w k => ?_) σ.Narrow
    (fun _ _ ⟨g, _, f, s, _⟩ => ((f.image _).subset s).of_finite_image (MulAction.injective g).injOn) (fun t q ε p => ?_) (fun δ p => ?_) (fun s q n δ p => ?_)
    ⟨c.tower, c.free⟩ graded quot (good := good) fun i => ?_).imp fun X => .imp_right <| .imp_right <| .imp fun _ => .imp_right fun h Q t δ σ' s one t0 above p q thin => ?_
  · simp only [iff, padOf_tens, Nat.cast_mul, mul_assoc]
    filter_upwards [(tendsto_vol_add Y p poly).eventually_lt_const l] with m l
    refine .of_forall fun s => ?_
    obtain ⟨a, sub⟩ := (g s).exists_box D
    obtain ⟨W, f⟩ := c.fill (p.add (thin m))
    filter_upwards [(((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)] with J l
    have r := mul_pos (z s J) q
    refine (((c.tendsto_ex (((g s).box J).card * Λ) (c.pad (g s) J (Z m) D) ⊥).const_mul Λ).eventually_le_const (lt_of_le_of_lt ?_ l)).mono (by simp [pad])
    grw [zero_add, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← c.ex_std_le (p.add (thin m)) f _ r, c.ex_triangle _ (c.std ((g s).box (a + J)) W),
      (graded_pad (thin m) p (fills m).1 sub J).ex_le (c.full_std _ (p.add (thin m)) f) r, zero_add, mul_assoc]
  · simp only [iff, padOf_tens, Nat.cast_mul, mul_assoc]
    refine .of_forall fun m => (fine m D).mono fun s fine => ?_
    obtain ⟨a, sub⟩ := (g s).exists_box D
    obtain ⟨W, f⟩ := c.fill p
    refine eventually_of_add a (((((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)).mono fun J l => ?_)
    have r := mul_pos (z s (a + J)) q
    rw [zero_add, div_mul_eq_mul_div, div_lt_iff₀' (z ..)] at l
    refine ((c.tendsto_ex (((g s).box (a + J)).card * Λ) (c.pad (g s) (a + J) (Z m) D) ⊥).eventually_const_le (k.trans_le ?_)).mono (by simp [pad])
    grw [c.one_le_ex_std p f r l, c.ex_triangle _ (c.pad (g s) (a + J) (Z m) D), (c.graded_std _ f.1).ex_le (full_pad (thin m) p (fills m) sub fine J) r, zero_add]
  · have one := poly.ratCast_smul q.le
    obtain ⟨W, f⟩ := c.fill (one.add one)
    refine (σ.exists_small (one.add one) f (half_pos p)).imp fun δ h => ⟨h.1, fun N n => ?_⟩
    simpa only [mul_one, zero_add, two_mul, add_smul] using defect one q le_rfl one_pos p ⟨W, f, by simpa only [mul_one] using h.2⟩ n
  · simp only [iff]
    obtain ⟨γ, e⟩ := exists_assoc
    refine (tiny (δ / 3 / 3) (by positivity)).mono fun m h => .of_forall fun s => .of_forall fun J =>
      σ.base (Φ := fun n P => σ.Narrow δ (Variety.tens (c.std ((g s).box J) (Z m) n) (ι '' P))) fun P _ k => ?_
    filter_upwards [h, k (δ / 3 / 3) (by positivity), σ.eventually_narrow (c.monomial_quots ((g s).box J)) p] with n h k l
    refine l _ (σ.tens h k) γ _ (subset_of_eq ?_)
    rw [image_tens ι]; simp only [std, tens_eq, image_image2]; exact image2_assoc (by simp [e, mul_assoc])
  · obtain ⟨W, f, e, C, C0, rays⟩ := σ.rays (Q := (n : ℝ) • H + H + H) (by fun_prop) (by positivity) (div_pos p three_pos) (div_pos q three_pos)
    exact ⟨_, _, growth poly one_pos (by simp) big q p C0.le f rays⟩
  · simp only [iff]
    obtain ⟨γ, e⟩ := exists_assoc
    obtain ⟨δ, p, all⟩ := shape i
    refine (tiny (δ / 3) (by positivity)).mono fun m h => .of_forall fun s => .of_forall fun J =>
      σ.base (Φ := fun n P => Shaped c.x (good i) (Variety.tens (c.std ((g s).box J) (Z m) n) (ι '' P))) fun P _ k => ?_
    filter_upwards [h, k (δ / 3) (by positivity), all ((g s).box J)] with n h k l
    refine ⟨γ, _, l _ (σ.tens h k), subset_of_eq_of_subset (b := Variety.tens (c.quots ((g s).box J) n) (ι '' Variety.tens (Z m n) (P n))) ?_ (tens_subset.2 ?_)⟩
    · rw [image_tens ι]; simp only [std, tens_eq, image_image2]; exact image2_assoc (by simp [e, mul_assoc])
    · rintro _ ⟨φ, a, rfl⟩ _ ⟨r, b, rfl⟩; exact ⟨_, mem_image2_of_mem a b, by simp [term, mul_assoc]⟩
  replace p : (0 : ℝ) < δ := mod_cast p
  replace big : 0 < Volume.vol Y Q := (Volume.vol_mono _ (poly.ratCast_smul t0.le) one above).trans_lt' (by rw [vol_smul Y poly]; positivity)
  exact ⟨fun a fin tiny => (h Q δ one).1 a (defect one t0 above big p thin ⟨1, A a, fin, by simp only [one_smul, image_id']; rfl, tiny⟩),
    fun n e C W f rays => (h Q δ one).2 _ _ _ ((growth one t0 above big q p C.cast_nonneg f rays).mono fun j ⟨μ, l, R, a, b⟩ =>
      ⟨μ, l, R, defect one t0 above big p thin a, by push_cast; exact b⟩)⟩

end FormsAsCovers.Powers.Vol
