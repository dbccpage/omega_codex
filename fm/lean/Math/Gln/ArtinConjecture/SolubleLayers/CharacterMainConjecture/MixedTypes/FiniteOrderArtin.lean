import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Limit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinFormalism

noncomputable section
namespace ArtinSoluble.C.Mix.Zero
open Z Zeta Filter

variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {T : Set (Place p)} {χ ψ : K.toSubgroup →* (𝕌 p)ˣ}
  {G : ℕ → Subgroup GQ} {S : ℕ → Set QPlace} {k l : ℕ → GQ → ℂ_[p]}

theorem not_subset (a : At t T χ) : ¬ T ⊆ above p t.conn := Set.not_subset.2 a.et

theorem isZero (ht : t.Good) (H : HasCochains t) (a : At t T χ) : t.IsZero K T (t.zero K T) := H.isZero ht a.le a.level (not_subset a)

theorem exists_fin (h : IsCh T χ) : ∃ c : K.toSubgroup →* ℂ_[p], IsFinChar T c ∧ ∀ g, algebraMap _ (𝕌 p) (c g) = χ g := by
  obtain ⟨n, hn⟩ := h.pow_eq
  have inj := (algebraMap ℂ_[p] (𝕌 p)).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  choose i _ e using fun g => (hζ.map_of_injective inj).eq_pow_of_pow_eq_one (ξ := (χ g).1)
    (by simpa using congrArg Units.val (DFunLike.congr_fun hn g))
  refine ⟨⟨⟨fun g => ζ ^ i g, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩,
    ⟨.desc _ _ ?_ inj, fun w hw g hg => inj (by simp [e, h.unr w hw g hg])⟩, fun _ => by simp [e]⟩
  simpa [Function.comp_def, e] using h.isLocallyConstant.comp Units.val

variable (χ k) in
def IsSeq : Prop := ∀ s (g : K.toSubgroup), ofSeq p s = g → ∀ᶠ m in NatHyperfilter, algebraMap _ (𝕌 p) (k m (s m)) = χ g

theorem exists_isSeq (h : IsCh T χ) : ∃ k, IsSeq χ k := by
  obtain ⟨c, fi, e⟩ := exists_fin h
  obtain ⟨F, _, hF⟩ := LimitFieldCharacters.exists_fields K
  obtain ⟨S, hS⟩ := hF.exists_setSeq h.level.1
  exact (exists_charSeq c fi.lc fi.unr hF hS).imp fun k h s g q => (h.2 s g q).mono fun m q => by rw [q, e]

theorem IsSeq.spec (q : IsSeq χ k) (ht : t.Good) (H : HasCochains t) (a : At t T χ) (hG : IsFieldSeq K.toSubgroup G) (hS : IsSetSeq T S) :
    Ultra.HasLim (fun m => t.val₀ (G m) (S m) (k m)) (t.zero K T fun g => χ g) ∧ ∀ᶠ m in NatHyperfilter, Z.IsChar (G m) (S m) (k m) ∧
      IsAlg B (G m) (k m) 0 ∧ Tendsto (t.valSeq (G m) (S m) (k m)) atTop (nhds (t.val₀ (G m) (S m) (k m))) := by
  obtain ⟨c, fi, e⟩ := exists_fin a.toIsCh
  have q' (s g h) := (q s g h).mono fun m q => (algebraMap ℂ_[p] (𝕌 p)).injective (q.trans (e g).symm)
  obtain ⟨ch, n, pos, st, pw⟩ := LimitFieldCharacters.char_steps hG hS ht fi q'
  simp only [← e]
  refine ⟨(isZero ht H a).val c G S k fi hG hS q', ?_⟩
  obtain ⟨_, _, -, ne⟩ := LimitFieldCharacters.exists_etale hG hS ht a.le a.level (not_subset a)
  filter_upwards [LimitFieldCharacters.ae_open hG, LimitFieldCharacters.ae_le hG a.le, LimitFieldCharacters.ae_lev hG hS a.level, ne, ch, st.step, pw] with m op le lv ne ch st pw
  exact ⟨ch, .of_finite op ⟨ch.1, ch.2, ch.3, by simp⟩ pos pw, H.tendsto_val₀ ht op le lv (Set.not_subset.2 ⟨_, ne.1 0⟩) ch st.finite⟩

theorem at_res (a : At t T χ) (hL : L.toSubgroup ≤ K.toSubgroup) : At t T (χ.comp (Subgroup.inclusion hL)) :=
  ⟨a.toIsCh.res hL, fun g hg => a.le g (hL hg), a.et⟩

theorem artin (p2 : p ≠ 2) (ht : t.Good) (H : HasCochains t) (a : At t T ψ) (hL : L.toSubgroup ≤ K.toSubgroup)
    (ker : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) : ∃ u, ‖u‖ = 1 ∧ ∀ χ : K.toSubgroup →* (𝕌 p)ˣ, IsCh T χ →
      (t.zero L T fun g => χ.comp (Subgroup.inclusion hL) g) = u * ∏ i ∈ Finset.range (orderOf ψ), t.zero K T fun g => (χ * ψ ^ i) g := by
  obtain ⟨G, hG⟩ : ∃ G, IsFieldSeq K.toSubgroup G := let ⟨_, _, h⟩ := LimitFieldCharacters.exists_fields K; ⟨_, h⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G, IsFieldSeq L.toSubgroup G := let ⟨_, _, h⟩ := LimitFieldCharacters.exists_fields L; ⟨_, h⟩
  obtain ⟨S, hS⟩ := hG.exists_setSeq a.level.1
  obtain ⟨l, hl⟩ := exists_isSeq a.toIsCh
  have inj := (algebraMap ℂ_[p] (𝕌 p)).injective
  have odd : Odd (orderOf ψ) := a.pow_eq.elim fun n e => (hp.out.odd_of_ne_two p2).pow.of_dvd_nat (orderOf_dvd_of_pow_eq_one e)
  have one (g) : ψ g ^ orderOf ψ = 1 := DFunLike.congr_fun (pow_orderOf_eq_one ψ) g
  have pw : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, l m g ^ orderOf ψ = 1 := los_eventually_forall fun s hs => (hl s ⟨_, (hG s).2 hs⟩ rfl).mono fun m e =>
    inj (by rw [map_pow, e, ← Units.val_pow_eq_pow_val, one]; simp)
  have gen : ∀ᶠ m in NatHyperfilter, ∃ g ∈ G m, IsPrimitiveRoot (l m g) (orderOf ψ) := by
    obtain ⟨⟨_, g, rfl⟩, e⟩ := Monoid.exists_orderOf_eq_exponent (G := ψ.range)
      ⟨_, odd.pos, by rintro ⟨_, g, rfl⟩; exact Subtype.ext (one g)⟩
    replace e : orderOf (ψ g) = _ := (Subgroup.orderOf_coe _).trans e
    have o : orderOf (ψ g) = orderOf ψ := (orderOf_dvd_of_pow_eq_one (one g)).antisymm (e ▸ orderOf_dvd_of_pow_eq_one
      (MonoidHom.ext fun x => congrArg Subtype.val (Monoid.pow_exponent_eq_one (ψ.rangeRestrict x))))
    obtain ⟨s, hs⟩ := L.exists_ofSeq g
    filter_upwards [(hG s).1 (by simpa using mul_mem g.2 (hL hs)), hl s (g * ⟨_, hL hs⟩) (by simp)] with m h e
    refine ⟨_, h, .of_map_of_injective ?_ inj⟩
    rw [e, map_mul, (ker ⟨_, hL hs⟩).1 hs, mul_one, ← o]
    exact IsPrimitiveRoot.coe_units_iff.2 (.orderOf _)
  have kr : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, (g ∈ G₁ m ↔ l m g = 1) := los_eventually_forall fun s hs => by
    have : ∀ᶠ m in NatHyperfilter, s m ∈ G₁ m ↔ ofSeq p s ∈ L := by
      by_cases h : ofSeq p s ∈ L
      exacts [((hG₁ s).1 h).mono fun _ k => iff_of_true k h, (Ultrafilter.eventually_not.2 (mt (hG₁ s).2 h)).mono fun _ k => iff_of_false k h]
    filter_upwards [this, hl s ⟨_, (hG s).2 hs⟩ rfl] with m i e
    rw [← map_eq_one_iff _ inj, e, Units.val_eq_one, ← ker, i]
  have : ∀ᶠ m in NatHyperfilter, ∃ u, ‖u‖ = 1 ∧ ∀ χ k, IsAlg B (G m) χ k → t.Crit k →
      t.val (G₁ m) (S m) t.conn χ = u * ∏ i ∈ Finset.range (orderOf ψ), t.val (G m) (S m) t.conn (χ * l m ^ i) := by
    filter_upwards [LimitFieldCharacters.ae_open hG, LimitFieldCharacters.ae_open hG₁, LimitFieldCharacters.ae_le hG a.le, LimitFieldCharacters.ae_lev hG hS a.level, (hl.spec ht H a hG hS).2, pw, gen, kr,
      hG.le hG₁ hL] with m op op₁ le lv ch pw gen kr le₁
    exact ht.val_artin op le lv (fun v m => lv.above v (char_of_mem_placesOf m)) (fun g hg => LimitFieldCharacters.conn_smul ht g (le hg)) ch.1 odd pw gen op₁
      fun g => ⟨fun h => ⟨le₁ h, (kr g (le₁ h)).1 h⟩, fun h => (kr g h.1).2 h.2⟩
  obtain ⟨u, hu⟩ := this.choice
  obtain ⟨z, hz⟩ := Ultra.exists_hasLim (hu.mono fun _ h => h.1.le)
  refine ⟨z, tendsto_nhds_unique hz.tendsto_norm (tendsto_const_nhds.congr' (hu.mono fun _ h => h.1.symm)), fun χ hχ => ?_⟩
  obtain ⟨k, hk⟩ := exists_isSeq hχ
  have b : At t T χ := ⟨hχ, a.le, a.et⟩
  have top := IsSeq.spec (χ := χ.comp (Subgroup.inclusion hL)) (k := k) (fun s g => hk s (Subgroup.inclusion hL g)) ht H (at_res b hL) hG₁ hS
  have low (i : ℕ) := IsSeq.spec (χ := χ * ψ ^ i) (k := fun m => k m * l m ^ i)
    (fun s g e => ((hk s g e).and (hl s g e)).mono fun m h => by simp [h.1, h.2]) ht H ⟨hχ.mul (a.toIsCh.pow i), a.le, a.et⟩ hG hS
  refine top.1.unique ((hz.mul (.prod _ fun i _ => (low i).1)).congr ?_)
  filter_upwards [hu, top.2, (Finset.range (orderOf ψ)).eventually_all.2 fun i _ => (low i).2, (hk.spec ht H b hG hS).2, LimitFieldCharacters.ae_open hG,
    LimitFieldCharacters.ae_le hG a.le] with m hu top low al op le
  refine tendsto_nhds_unique ((tendsto_finset_prod _ fun i hi => (low i hi).2.2).const_mul _) (top.2.2.congr fun j => ?_)
  have a := al.2.1.mul ((ht.isEta.alg.res le op).zpow j.factorial)
  rw [zpow_natCast] at a
  simp only [Typ.valSeq, mul_right_comm (k m) _ (t.eta ^ _)]
  exact hu.2 _ _ a fun g => by by_cases m : g ∈ t.Φ <;> simp [m, Nat.succ_le_iff, j.factorial_pos]

end ArtinSoluble.C.Mix.Zero
