import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Exponent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Mellin
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.UniformExponent

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset Filter
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ ψ : K.toSubgroup →* (𝕌 p)ˣ}

theorem input_of (hp : p ≠ 2) (ht : t.Good) (H : Zeta.HasCochains t) : Input t :=
  ⟨hp, ht, isGerms_thetaZeroGerms hp ht H, fun a => H.hasPole ht a.le a.level (Set.diff_nonempty.1 a.et),
    fun a => H.isZero ht a.le a.level (Set.diff_nonempty.1 a.et)⟩

variable (W) in
theorem Input.C8_3 (H : Input t) (hK : t.Over K) (hS : IsLevel K S) : ∃ (U : Set (Place p)) (a : ℤ_[p]ˣ), Wide t K U ∧
    (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ ∃ l ∈ V t K U, (l ≠ 1 ∧ ∃ g, l (toCl _ U g) = .ofAdd 1) ∧
    ∀ T, U ⊆ T → (∀ w ∈ T \ S, w.IsDeep K) → ∀ χ : K.toSubgroup →* (𝕌 p)ˣ, IsCh T χ →
      (∀ g, l (toCl _ U g) = .ofAdd 1 → χ g ≠ 1 ∧ orderOf (χ g) = orderOf χ) → ∃ b, IsExp t W χ b ∧ (orderOf χ : ℤ_[p]) ∣ a - b := by
  have pp := (Fact.out : p.Prime)
  obtain ⟨U, l, m, wide, hl, dU, mS, two⟩ := exists_two_dirs H.odd H.good hK hS
  have hU := wide.level
  have l1 : l ≠ 1 := by rintro rfl; obtain ⟨g, _, -, -, e, -⟩ := two _ (.inl rfl); simpa using e.symm
  have a1 : At (K := K) t U 1 := ⟨.one hU, hK, wide.et⟩
  choose ν ν1 ν2 using fun n => exists_char p (𝕌 p) (n + 1)
  let ψ := fun n => ((ν n).comp m.toMonoidHom).comp (toCl K.toSubgroup U).toMonoidHom
  have ch : ∀ n, IsCh U (ψ n) := fun n => .of_cl hU _ fun _ => ν2 n _
  have o1 : ∀ n g, m (toCl _ U g) = .ofAdd 1 → orderOf (ψ n g) = p ^ (n + 1) := fun n g e => (congrArg (fun x => orderOf (ν n x)) e).trans (ν1 n)
  have o2 : ∀ n, orderOf (ψ n) = p ^ (n + 1) := fun n => by
    obtain ⟨_, g, -, -, -, -, e⟩ := two _ (.inl rfl)
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun _ => ν2 n _)) (o1 n g e ▸ orderOf_dvd_of_pow_eq_one (apply_pow_orderOf _ g))
  have ne : ∀ n, ψ n ≠ 1 := fun n e => by simpa [pp.ne_one] using (o2 n).symm.trans (orderOf_eq_one_iff.2 e)
  choose b hb using fun n => H.C8_1 W ⟨ne n, fun D hD => by obtain ⟨_, h, -, a, -, -, e⟩ := two D hD; exact ⟨h, a, by rw [o1 n h e, o2]⟩⟩
    ⟨at_of a1 (ch n) le_rfl, fun w hw t => dU w ⟨hw.1, fun k => by
      obtain ⟨g, a, e⟩ := mS w (hS.pPlaces_subset k)
      simpa [t g a, pp.ne_one] using (o1 n g e).symm⟩, l, hl, l1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], Tendsto (fun n => (b n : ℤ_[p])) (hyperfilter ℕ) (nhds a) := ⟨_, ((hyperfilter ℕ).map _).le_nhds_lim⟩
  have cong : ∀ k : ℕ, ∃ n, (p : ℤ_[p]) ^ k ∣ a - b n ∧ k ≤ n := fun k =>
    (((ha.const_sub a).eventually ((IsFiniteZpModule.isClopen_dvd k).2.mem_nhds (by simp))).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop k))).exists
  have ua : IsUnit a := by
    by_contra n
    obtain ⟨i, d, -⟩ := cong 1
    rw [pow_one, dvd_sub_right ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 n)), ← PadicInt.norm_lt_one_iff_dvd] at d
    exact (hb i).1 (by simpa using d)
  refine ⟨U, ua.unit, wide, dU, l, hl, ⟨l1, (two _ (.inl rfl)).imp fun _ ⟨_, h⟩ => h.2.2.1⟩, fun T k dT χ h gen => ?_⟩
  obtain ⟨r, hr⟩ := h.orderOf_eq
  obtain ⟨n, d, le⟩ := cong r
  have hV := at_of a1 (isCh_union_ramified h hU) Set.subset_union_left
  have z : ∀ g, m (toCl _ U g) = 1 → ψ n g = 1 := fun g e => (congrArg (ν n) e).trans (map_one _)
  refine ⟨b n, H.exp_of_apart ⟨⟨hV, dir_mono le_rfl Set.subset_union_left ⟨l, hl, l1⟩, fun w ⟨hw, _⟩ nd => ?c3⟩, ?c1, fun D hD => ?c2⟩
    ⟨⟨at_of hV ((ch n).mono hV.level Set.subset_union_left) le_rfl, dir_mono le_rfl Set.subset_union_left ⟨l, hl, l1⟩, fun w ⟨hw, _⟩ nd => ?c5⟩,
      ne n, fun D hD => ?c4⟩ (by rw [hr, o2]; exact pow_dvd_pow p (by omega)) (hb n), by simpa [hr] using d⟩
  case c1 =>
    obtain ⟨g, _, -, -, e, -⟩ := two _ (.inl rfl)
    exact fun k => (gen g e).1 (by simp [k])
  case c2 =>
    obtain ⟨g, _, a, -, e, e', -⟩ := two D hD
    exact ⟨g, a, z g e', (gen g e).2⟩
  case c3 =>
    by_cases c : w ∈ U
    · obtain ⟨g, _, a, -, e, e', -⟩ := two _ (.inr ⟨w, ⟨by_contra fun k => nd (dU w ⟨c, k⟩), ‹_›⟩, rfl⟩)
      exact ⟨g, a, z g e', (gen g e).1⟩
    · obtain ⟨g, a, e⟩ := not_forall₂.1 (hw.resolve_left c).2
      exact ⟨g, w.I_le_D a, (ch n).unr w c g a, e⟩
  case c4 =>
    obtain ⟨g, y, a, a', e, e', ey⟩ := two D hD
    have := NeZero.of_pos h.orderOf_pos
    obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.iff_orderOf.2 (gen g e).2).eq_pow_of_mem_rootsOfUnity (apply_pow_orderOf χ y⁻¹)
    exact ⟨y * g ^ i, D.mul_mem a' (D.pow_mem a i), by simp [hi], by simp [z g e', o1 n y ey, o2]⟩
  case c5 =>
    obtain ⟨g, a, e⟩ := mS w (by_contra fun c => nd (dT w ⟨hw.elim (k ·) (·.1), c⟩))
    refine ⟨g ^ orderOf χ, w.D.pow_mem a _, by simp [apply_pow_orderOf], ?_⟩
    rw [map_pow, Ne, ← orderOf_dvd_iff_pow_eq_one, o1 n g e, hr, Nat.pow_dvd_pow_iff_le_right pp.one_lt]; omega

theorem isSen_congr {c} (h : fr.IsSen χ c) (e : ∀ i (g : K.toSubgroup), ↑g ∈ (fr.place i).D → (ψ g = 1 ↔ χ g = 1)) : fr.IsSen ψ c := by
  have k : ∀ i, ∀ g ∈ (fr.place i).D, g ∈ ψ.ker.map K.toSubgroup.subtype ↔ g ∈ χ.ker.map K.toSubgroup.subtype := fun i g hg =>
    exists_congr fun x => and_congr_left fun (a : ↑x = g) => e i x (a ▸ hg)
  refine ⟨fun i g hg => ⟨(h.mem i g hg).1, (k i g (h.mem i g hg).1).2 (h.mem i g hg).2⟩, fun i f hf => h.wt i f ?_⟩
  convert hf using 2
  exact Set.ext fun s => (k i _ (Place.mem_D_smul.2 (by simpa [decAt, mul_assoc] using B.dec_mem_D 1 s))).symm

theorem char_mul {N b : ℕ} {a : ℤ_[p]} {ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ} (h : ∀ x, ν x ^ p ^ N = 1) (d : (p : ℤ_[p]) ^ N ∣ a - b) (x) :
    ν (.ofAdd (a * x)) = ν (.ofAdd x) ^ b := by
  obtain ⟨r, hr⟩ := d
  rw [show a * x = p ^ N • (r * x) + b • x by simp; linear_combination x * hr, ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow, h, one_mul]

theorem twist_order {n N : ℕ} (hn : orderOf χ = p ^ n) (lt : n < N) (l : Dir p (Cl K.toSubgroup T)) {ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ}
    (h1 : ∀ x, ν x ^ p ^ N = 1) (h2 : orderOf (ν (.ofAdd 1)) = p ^ N) {g} (hg : l (toCl _ T g) = .ofAdd 1) :
    (χ * chr l ν) g ≠ 1 ∧ orderOf ((χ * chr l ν) g) = orderOf (χ * chr l ν) ∧ orderOf (χ * chr l ν) = p ^ N := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := N) (by omega)
  have e : ∀ k ≥ n, ∀ g, (χ * chr l ν) g ^ p ^ k = ν (l (toCl _ T g)) ^ p ^ k := fun k hk g => by
    have : χ g ^ p ^ k = 1 := DFunLike.congr_fun ((orderOf_dvd_iff_pow_eq_one (x := χ)).1 (hn ▸ pow_dvd_pow p hk)) g
    rw [MonoidHom.mul_apply, mul_pow, this, one_mul]; rfl
  have ne : ¬ (χ * chr l ν) g ^ p ^ N = 1 := by
    rw [e N (by omega), hg, ← orderOf_dvd_iff_pow_eq_one, h2, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]; omega
  have o := orderOf_eq_prime_pow ne ((e _ lt.le g).trans (h1 _))
  have o' : orderOf (χ * chr l ν) = p ^ (N + 1) := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun g => (e _ lt.le g).trans (h1 _)))
    (o ▸ orderOf_dvd_of_pow_eq_one (apply_pow_orderOf _ g))
  exact ⟨fun k => ne (by rw [k, one_pow]), o.trans o'.symm, o'⟩

variable (t K S U W) in
def Cross (a : ℤ_[p]) : Prop := ∀ T, U ⊆ T → (∀ w ∈ T \ S, w.IsDeep K) → ∀ χ : K.toSubgroup →* (𝕌 p)ˣ, IsCh T χ →
  (∀ w ∈ etale t T, TrivOn χ w.D → w.IsDeep K ∧ ∀ g : K.toSubgroup, ↑g ∈ w.D → toCl _ U g = 1) →
  ∀ b : ℕ, (orderOf χ : ℤ_[p]) ∣ a - b → ∀ (fr : Frame t K) (Δ : fr.Form T W) c, fr.IsXi Δ → fr.IsSen χ c → ∀ l ∈ V t K T, ∀ m ∈ V t K T,
    ∀ i ≤ nT t T χ, coeff i (thetaZeroGerms t K T χ l) * coeff (nT t T χ) (along Δ (pt W T (χ ^ b)) c m) =
      0 ^ (nT t T χ - i) * coeff (nT t T χ) (thetaZeroGerms t K T χ m) * coeff (nT t T χ) (along Δ (pt W T (χ ^ b)) c l)

variable (W) in
theorem Input.cross (H : Input t) (hK : t.Over K) (hS : IsLevel K S) : ∃ (U : Set (Place p)) (a : ℤ_[p]ˣ), Wide t K U ∧
    (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ Cross t K S U W a := by
  obtain ⟨U, a, wide, dU, l₀, hl₀, ⟨l1, g₀, e₀⟩, ex⟩ := H.C8_3 W hK hS
  refine ⟨U, a, wide, dU, fun T k dT χ h ln b hb fr Δ c hΔ hc m hm m' hm' j hj => sub_eq_zero.1 ?_⟩
  obtain ⟨l, hl, el⟩ : ∃ l ∈ V t K T, ∀ g, l (toCl _ T g) = l₀ (toCl _ U g) := ⟨_, comp_mem le_rfl k hl₀, by simp⟩
  have a1 : At (K := K) t T 1 := at_of ⟨.one wide.level, hK, wide.et⟩ (.one h.level) k
  obtain ⟨r, v, hv⟩ := IsPrimeSet.exists_reps (K := K) (S := {w ∈ T | ¬ TrivOn χ w.D})
    ⟨fun g hg w hw => ⟨h.level.stable g hg w hw.1, fun t => hw.2 (t.of_mem (mem_prime_comm ⟨g, hg, rfl⟩))⟩,
      h.level.finite.subset (Set.image_mono fun _ h => h.1)⟩
  choose g gD g1 using fun i => not_forall₂.1 (hv.mem i).2
  have mono : ∀ (z : 𝕌 p) x, Mellin (p := p) fun ν => z * (ν x : 𝕌 p) := fun z x => ⟨‖z‖, fun N => ⟨.monomial (x.toAdd.appr N) z,
    fun i => by rw [Polynomial.coeff_monomial]; split_ifs <;> simp, fun ν hν => by
      have := char_mul hν (Ideal.mem_span_singleton.1 (x.toAdd.appr_spec N)) 1
      rw [mul_one, ofAdd_toAdd] at this; simp [this]⟩⟩
  have M : Mellin (∏ i, fun ν => 1 - χ (g i) * ν (l (toCl _ T (g i)))) := prod_induction _ _ (fun _ _ => Mellin.mul)
    (by simpa [Pi.one_def] using mono 1 1) fun i _ => by simpa using (mono 1 1).sub (mono _ _)
  have cst : Mellin (p := p) fun _ => 0 ^ (nT t T χ - j) := by simpa using mono (0 ^ (nT t T χ - j)) 1
  have mz := fun m hm => mellin_thetaZeroGerms₂ (m := m) (H.zero a1) h hl hm
  have mx := fun m => mellin_along (h.pow b) Δ c ((pw _ (a : ℤ_[p])).comp l) m (nT t T χ)
  obtain ⟨n, hn⟩ := h.orderOf_eq
  have z := (M.mul (((mz m hm j).mul (mx m')).sub ((cst.mul (mz m' hm' (nT t T χ))).mul (mx m)))).eq_zero n fun N ν lt ν1 ν2 => ?_
  · have one : ∀ (χ : K.toSubgroup →* (𝕌 p)ˣ) (l : Dir p (Cl K.toSubgroup T)), χ * chr l 1 = χ := fun χ _ => mul_one χ
    simp only [one, Finset.prod_apply] at z
    exact (mul_eq_zero.1 z).resolve_left (prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun e => g1 i (by simpa using e.symm))
  rw [mul_eq_zero, or_iff_not_imp_left, Finset.prod_apply]
  intro ne
  have h' : IsCh T (χ * chr l ν) := h.mul (.of_cl h.level _ fun _ => ν1 _)
  have ap : ∀ g, (χ * chr l ν) g = χ g * ν (l (toCl _ T g)) := fun _ => rfl
  obtain ⟨b', hb', d⟩ := ex T k dT _ h' fun g hg => (twist_order hn lt l ν1 ν2 ((el g).trans hg)).imp_right (·.1)
  rw [(twist_order hn lt l ν1 ν2 ((el g₀).trans e₀)).2.2, Nat.cast_pow] at d
  rw [hn, Nat.cast_pow] at hb
  have eb : χ ^ b = χ ^ b' := pow_eq_pow_iff_modEq.2 (Nat.modEq_iff_dvd.2 (by
    rw [hn, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]; simpa using hb.sub ((pow_dvd_pow _ lt.le).trans d)))
  rw [show χ ^ b * chr ((pw _ (a : ℤ_[p])).comp l) ν = (χ * chr l ν) ^ b' from MonoidHom.ext fun g => by
    rw [eb, MonoidHom.pow_apply, ap, mul_pow]
    exact congrArg (χ g ^ b' * ·) ((congrArg ν (padicPower_ofAdd _)).trans (char_mul ν1 d (l (toCl _ T g)).toAdd))]
  have same : ∀ w ∈ etale t T, (TrivOn (χ * chr l ν) w.D ↔ TrivOn χ w.D) := fun w hw => ⟨fun e => by_contra fun n => ne (by
      obtain ⟨i, hi⟩ := hv.surj w ⟨hw.1, n⟩
      exact prod_eq_zero (mem_univ i) (sub_eq_zero.2 (congrArg Units.val (e.of_mem (mem_prime_comm hi) _ (gD i))).symm)),
    fun e g hg => by simp only [ap, e g hg, el, (ln w hw e).2 g hg, map_one, mul_one]⟩
  obtain ⟨_, -, R⟩ := hb'.2 T ⟨at_of a1 h' le_rfl, fun w hw e => (ln w hw ((same w hw).1 e)).1, dir_mono le_rfl k ⟨l₀, hl₀, l1⟩⟩
  rw [show nT t T (χ * chr l ν) = nT t T χ from congrArg (nPrimes _) (Set.sep_ext_iff.2 same)] at R
  obtain ⟨r, -, R⟩ := R.sim sim_refl (hΔ.sim H.odd H.good (at_of a1 (h'.pow b') le_rfl) (isSen_congr hc fun i g hg => by
    rw [h'.pow_iff hb'.1, ap, hl _ (fr.place_mem H.good hK i) g hg, map_one, mul_one]))
  obtain ⟨x, x1, x2⟩ := R m hm
  obtain ⟨y, y1, y2⟩ := R m' hm'
  obtain e | lt := hj.eq_or_lt
  · rw [e, x1.coeff, x2.coeff, y1.coeff, y2.coeff, Nat.sub_self]; ring
  · simp only [(lead_iff.1 x1).1 j lt, zero_pow (Nat.sub_ne_zero_of_lt lt), zero_mul, sub_self]

end ArtinSoluble.C.Mix.Wt0
