import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitDistribution
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Distribution
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitFields.Pole

namespace ArtinSoluble.C.Zeta
open Z Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)}

theorem HasCochains.isZero (H : HasCochains t) (h : t.Good) (hK : t.Over K) (hT : IsLevel K T) (et : ¬ T ⊆ above p t.conn) :
    t.IsZero K T (t.zero K T) := by
  exact (LimitFieldCharacters.main H h hK hT et).1

theorem eq_zero_of_chars {N : ℕ} {C : ℝ} (Θ : (K.toSubgroup → Ultra ℂ_[p]) →ₗ[Ultra ℂ_[p]] Ultra ℂ_[p])
    (b : ∀ f, IsLimFn T f → t.Cond N f → ∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖Θ f‖ ≤ C * r)
    (e : ∀ χ : K.toSubgroup →* ℂ_[p], IsFinChar T χ → t.Cond N χ → Θ (up χ) = 0) {f} (hf : IsLimFn T f) (c : t.Cond N f) :
    Θ f = 0 := by
  exact LimitFieldCharacters.vanish Θ (fun _ _ _ _ => map_add Θ _ _) (fun _ _ _ => map_smul Θ _ _) b e hf c

theorem HasCochains.hasPole (H : HasCochains t) (h : t.Good) (hK : t.Over K) (hT : IsLevel K T) (et : ¬ T ⊆ above p t.conn) :
    t.HasPole K T := by
  exact (LimitFieldCharacters.main H h hK hT et).2

theorem HasCochains.zero_norm (H : HasCochains t) (h : t.Good) (hK : t.Over K) (hT : IsLevel K T) (et : ¬ T ⊆ above p t.conn)
    {w : Place p} (hw : w ∉ T) {φ : K.toSubgroup} (hφ : w.IsFrob K φ) {N : ℕ} (hN : 0 < N) {f} (hf : IsLimFn T f)
    (c : t.Cond N f) : t.zero K (T ∪ w.prime K) f = t.zero K T fun g => f g - f (φ * g) := by
  have z := H.isZero h hK hT et
  have z' := H.isZero h hK (hT.union (w.isPrimeSet_prime K.toSubgroup)) fun k => et (Set.subset_union_left.trans k)
  obtain ⟨C, hC⟩ := z.bound N hN
  obtain ⟨C', hC'⟩ := z'.bound N hN
  refine (sub_eq_zero.1 (eq_zero_of_chars (C := C' + (C + C)) (t.zero K (T ∪ w.prime K) - (t.zero K T - t.zero K T ∘ₗ LinearMap.funLeft _ _ (φ * ·)))
    (fun f a c r b => ?_) (fun χ fi _ => sub_eq_zero.2 ?_) hf c)).trans (map_sub (t.zero K T) _ _).symm
  · rw [add_mul, add_mul]
    exact norm_sub_le_of_le (hC' f (a.mono Set.subset_union_left) c r b) (norm_sub_le_of_le (hC f a c r b) (hC (fun g => f (φ * g))
      ⟨⟨fun g x y => by rw [← mul_assoc, a.comm, mul_assoc], fun v n g i m => by rw [← mul_assoc, a.unr v n _ i m]⟩, a.cont.comp (by fun_prop)⟩
      (fun v n g i m => by simp only [← mul_assoc, c v n _ i m]) r fun _ => b _))
  change _ = t.zero K T (up χ) - t.zero K T fun g => up χ (φ * g)
  rw [show (fun g => up χ (φ * g)) = up χ φ • up χ by funext g; simp only [up, map_mul, Pi.smul_apply, smul_eq_mul], map_smul, smul_eq_mul, ← one_sub_mul]
  obtain ⟨F, _, hF⟩ := LimitFieldCharacters.exists_fields K
  obtain ⟨S, hS⟩ := hF.exists_setSeq hT.1
  obtain ⟨_, _, -, ne⟩ := LimitFieldCharacters.exists_etale hF hS h hK hT et
  obtain ⟨k, ch, e⟩ := exists_charSeq χ fi.lc fi.unr hF hS
  obtain ⟨-, n, pos, st, pw⟩ := LimitFieldCharacters.char_steps hF hS h fi e
  obtain ⟨v, hv⟩ := exists_ofSeq_mem_prime K w
  obtain ⟨ψ, fr, fr'⟩ := hF.exists_frob v
  have hS' := hS.union (hF.prime v)
  rw [Place.prime_eq_of_mem hv] at hS'
  obtain ⟨g, hg, ev⟩ := hv
  have nv : Place.ofSeq p v ∉ T := ev ▸ mt (hT.stable.smul_mem_iff hg).1 hw
  have eq : χ ⟨_, fr'.mem⟩ = χ φ := by
    have := fi.unr _ nv ((⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹)⁻¹ * ⟨_, fr'.mem⟩) ((ev ▸ hφ.smul hg).isFrob_iff.1 fr').1
    rw [← mul_inv_cancel_left (⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹) ⟨_, fr'.mem⟩, map_mul, this, mul_one, map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
  refine (z'.val χ _ _ k ⟨fi.lc, fi.unr.mono Set.subset_union_left⟩ hF hS' e).unique (((Ultra.HasLim.one.sub (.const (χ φ))).mul (z.val χ _ _ k fi hF hS e)).congr ?_)
  filter_upwards [LimitFieldCharacters.ae_open hF, LimitFieldCharacters.ae_le hF hK, LimitFieldCharacters.ae_lev hF hS hT, ne, ch, st.step, pw, (hS.not_mem v).1 nv, fr, (hF ψ).1 fr'.mem, e ψ ⟨_, fr'.mem⟩ rfl]
    with m op le lv ne ch st pw nv fr me e
  rw [LimitFieldCharacters.val₀_norm H h op le lv (Set.not_subset.2 ⟨_, ne.1 0⟩) ch st.finite pos pw nv fr me, e, eq]

theorem HasCochains.zero_katz {star : Bool} (H : HasCochains (.katz B star)) {π : ℕ → Form} (s : Seq B K π T)
    (a : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) {f} (hf : IsLimFn T f) : (Typ.katz B star).zero K T f = B.lim star π T f := by
  have h := Typ.good_katz B star
  have mx := Typ.mixed_katz B star
  have z := H.isZero h s.le_E s.level fun sub => by
    obtain ⟨g, n⟩ : ∃ g, g ∉ (Typ.katz B star).Φ := not_forall.1 fun a => (h.conj_mem 1).1 (a _) (a _)
    have m := (LimitFieldCharacters.setSeq_conn h fun _ => B.inducedPlace g).1 (sub (s.level.pPlaces_subset (B.place_mem g)))
    exact Set.eq_empty_iff_forall_notMem.1 mx (B.inducedPlace g) ⟨eventually_const.1 m, (B.placesOf_eq _).symm.subset ⟨g, n, rfl⟩⟩
  obtain ⟨C, hC⟩ := z.bound 1 one_pos
  obtain ⟨S, hS⟩ := s.exists_set
  refine sub_eq_zero.1 (LimitFieldCharacters.vanish (t := .katz B star) (N := 1) (C := C + 1) (fun f => (Typ.katz B star).zero K T f - B.lim star π T f)
    (fun f k a b => by rw [map_add, sub_add_sub_comm, ← s.add a b]; rfl) (fun z f a => by rw [map_smul, mul_sub, ← s.smul a]; rfl)
    (fun f a c r b => add_one_mul C r ▸ norm_sub_le_of_le (hC f a c r b) (s.norm_le a b)) (fun χ fi _ => sub_eq_zero.2 ?_) hf fun _ ⟨_, m, _⟩ => (mx.subset m).elim)
  obtain ⟨k, ch, e⟩ := exists_charSeq χ fi.lc fi.unr s.field hS
  obtain ⟨-, n, -, st, -⟩ := LimitFieldCharacters.char_steps s.field hS h fi e
  refine ((z.val χ _ _ k fi s.field hS e).congr ?_).unique (s.hasLim star (fi.lc.comp _).continuous hS st.lim (ch.mono fun _ h => h.isFn))
  filter_upwards [s.ae_le, a, LimitFieldCharacters.ae_lev s.field hS s.level, ch, st.step] with m le a lv ch st using val₀_katz s.z star le a lv ch st.finite

end ArtinSoluble.C.Zeta
