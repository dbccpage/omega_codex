import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.SmoothCochains
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
namespace ArtinSoluble.R.Local
open DiscreteCohomology
section
variable {G : Type} [Group G] [TopologicalSpace G] {K L D : Subgroup G} {R M : Type} [Ring R] [AddCommGroup M]
  [Module R M] (hL : L ≤ K) (ρ : Representation R K M) {z : K → K → M}

theorem Z2_res : z ∈ Z2 ρ (D ⊓ L) ↔ (fun a b => z (Subgroup.inclusion hL a) (Subgroup.inclusion hL b)) ∈
    Z2 (ρ.comp (Subgroup.inclusion hL)) D :=
  ⟨fun ⟨⟨U, hU⟩, h⟩ => ⟨⟨U, fun a b u v ha hb hu hv => hU ⟨a, hL a.2⟩ ⟨b, hL b.2⟩ ⟨u, hL u.2⟩ ⟨v, hL v.2⟩
      ⟨ha, a.2⟩ ⟨hb, b.2⟩ ⟨hu, u.2⟩ ⟨hv, v.2⟩⟩,
    fun a b c ha hb hc => h ⟨a, hL a.2⟩ ⟨b, hL b.2⟩ ⟨c, hL c.2⟩ ⟨ha, a.2⟩ ⟨hb, b.2⟩ ⟨hc, c.2⟩⟩,
  fun ⟨⟨U, hU⟩, h⟩ => ⟨⟨U, fun a b u v ha hb hu hv => hU ⟨a, ha.2⟩ ⟨b, hb.2⟩ ⟨u, hu.2⟩ ⟨v, hv.2⟩ ha.1 hb.1 hu.1 hv.1⟩,
    fun a b c ha hb hc => h ⟨a, ha.2⟩ ⟨b, hb.2⟩ ⟨c, hc.2⟩ ha.1 hb.1 hc.1⟩⟩

theorem B2_res : z ∈ B2 ρ (D ⊓ L) ↔ (fun a b => z (Subgroup.inclusion hL a) (Subgroup.inclusion hL b)) ∈
    B2 (ρ.comp (Subgroup.inclusion hL)) D := by
  constructor
  · rintro ⟨y, ⟨U, hU⟩, h⟩
    exact ⟨y ∘ Subgroup.inclusion hL, ⟨U, fun a b ha hb => hU ⟨a, hL a.2⟩ ⟨b, hL b.2⟩ ⟨ha, a.2⟩ ⟨hb, b.2⟩⟩,
      fun a b ha hb => h ⟨a, hL a.2⟩ ⟨b, hL b.2⟩ ⟨ha, a.2⟩ ⟨hb, b.2⟩⟩
  · rintro ⟨y, ⟨U, hU⟩, h⟩
    obtain ⟨y, rfl⟩ := (Subgroup.inclusion_injective hL).surjective_comp_right y
    exact ⟨y, ⟨U, fun a b ha hb => hU ⟨a, ha.2⟩ ⟨b, hb.2⟩ ha.1 hb.1⟩, fun a b ha hb => h ⟨a, ha.2⟩ ⟨b, hb.2⟩ ha.1 hb.1⟩
end

variable {p : ℕ} [Fact p.Prime]

theorem isOpen_dvd {a : ℤ_[p]} (ha : a ≠ 0) : IsOpen {x : ℤ_[p] | a ∣ x} := by
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p (s := Ideal.span {a}) (by simpa using ha)
  simp only [← Ideal.mem_span_singleton, hn, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
  exact isOpen_lt continuous_norm continuous_const

theorem toZModPow_eq_zero {n : ℕ} {x : ℤ_[p]} : PadicInt.toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem isDual {K L : LimitField p} (hL : L ≤ K) (v : Place p) (n : ℕ)
    (hε : ∀ g ∈ L, PadicInt.toZModPow n (eps p g : ℤ_[p]) = 1) :
    IsDual K.toSubgroup (v.D ⊓ L) (p ^ n) := by
  have hL' : L.toSubgroup ≤ K.toSubgroup := hL
  have hε' : ∀ {W : Type} [AddCommGroup W], (∀ w : W, p ^ n • w = 0) → ∀ (g : L.toSubgroup) (w : W),
      pmul (eps p g : ℤ_[p]) w = w := fun h g w => by
    rw [pmul_eq_of_cast (k := 1) h (by simpa using hε g g.2), one_smul]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, -, hf⟩ := v.exists_unramChar L
    obtain ⟨φ, hφ⟩ := v.exists_isFrob L
    have : ∀ (g : K.toSubgroup) (h : (g : 𝔾 p) ∈ v.D ⊓ L), ∃ x, x = PadicInt.toZModPow n (f ⟨g, h⟩).toAdd := by simp
    choose! ν hν using this
    have hadd : ∀ a b : K.toSubgroup, (a : 𝔾 p) ∈ v.D ⊓ L → (b : 𝔾 p) ∈ v.D ⊓ L → ν (a * b) = ν a + ν b := by
      intro a b ha hb
      rw [hν a ha, hν b hb, hν (a * b) (Subgroup.mul_mem _ ha hb), ← map_add, ← toAdd_mul, ← map_mul]; rfl
    obtain ⟨U, hU⟩ := LayerTower.exists_sub_nhds (((isOpen_dvd (a := (p : ℤ_[p]) ^ n) (NeZero.ne _)).preimage
      (continuous_toAdd.comp f.continuous)).mem_nhds (by simp))
    refine ⟨ν, ⟨⟨U, fun a u ha hu h => ?_⟩, hadd⟩, ⟨φ, hL hφ.mem⟩, ⟨hφ.mem_D, hφ.mem⟩, ?_⟩
    · rw [hadd a u ha hu, hν u hu, add_eq_left]; exact toZModPow_eq_zero.2 (hU ⟨u, hu⟩ h)
    · rw [hν _ ⟨hφ.mem_D, hφ.mem⟩, hf _ hφ]; simp
  · have tw : Dual.IsTwist (triv L.toSubgroup (p ^ n)) :=
      ⟨.zmod n, fun g a => (hε' (ZModModule.char_nsmul_eq_zero _) g a).symm⟩
    obtain ⟨c, hc, h1⟩ := Dual.inv_surj tw v 1
    obtain ⟨r, hr⟩ := (Subgroup.inclusion_injective hL').hasLeftInverse
    refine ⟨fun a b => c (r a) (r b), (Z2_res hL' _).2 (by simp only [hr _]; exact hc), fun x hx => ?_⟩
    rw [B2_res hL'] at hx
    simp only [hr _, mul_comm _ x] at hx
    have := (Dual.inv_map tw (.zmod n) (AddMonoidHom.mulLeft x) hc).symm.trans
      ((Dual.inv_eq_zero_iff tw (Submodule.smul_mem _ x hc)).2 hx)
    simpa [h1] using this
  · intro R W _ _ _ ρ hρ hq z hz h
    let σ : Representation R L.toSubgroup W := ρ.comp (Subgroup.inclusion hL')
    have sm : Smooth σ := fun m => (hρ m).imp fun U hU g hg => hU _ hg
    have hle : aug ρ (v.D ⊓ L) ≤ Dual.coinvRel σ v := Submodule.span_mono (by
      rintro _ ⟨g, hg, m, rfl⟩; exact ⟨⟨g, hg.2⟩, m, hg.1, by rw [hε' hq]; rfl⟩)
    refine (B2_res hL' ρ).2 ((Dual.trace_eq_zero_iff sm ⟨n, hq⟩ ((Z2_res hL' ρ).1 hz)).1 ?_)
    refine Eq.trans ?_ ((Dual.trace_eq_zero_iff (w := v) sm ⟨n, hq⟩ (zero_mem _)).2 (zero_mem _))
    unfold Dual.trace
    congr 1; funext a b
    exact (Submodule.Quotient.mk_eq_zero _).2 (hle (h _ _))

theorem mem_B2_of_dvd {K L L' : LimitField p} (hL : L ≤ K) (hL' : L' ≤ L) (v : Place p)
    (hε : ∀ g ∈ L, PadicInt.toZMod (eps p g : ℤ_[p]) = 1) (hd : p ∣ L'.toSubgroup.relIndex (v.D ⊓ L))
    {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {ρ : Representation R K.toSubgroup V}
    (hp : ∀ x : V, p • x = 0) (hV : TrivialOn ρ v.D) : Z2 ρ (v.D ⊓ L) ≤ B2 ρ (v.D ⊓ L') := by
  intro z hz
  have hLK : L.toSubgroup ≤ K.toSubgroup := hL
  have hp' : ∀ x : V, p ^ 1 • x = 0 := by simpa using hp
  have T : IsTorsionKilledByPow p V := ⟨1, hp'⟩
  have e : ∀ g : L.toSubgroup, (g : 𝔾 p) ∈ v.D → ∀ x, Dual.twist L.toSubgroup T g x =
      ρ.comp (Subgroup.inclusion hLK) g x := fun g hg x => by
    refine Eq.trans ((pmul_eq_of_cast (k := 1) hp' ?_ x).trans (one_smul _ _)) (hV (Subgroup.inclusion hLK g) hg x).symm
    rw [Nat.cast_one, ← sub_eq_zero, ← map_one (PadicInt.toZModPow 1), ← map_sub, toZModPow_eq_zero, pow_one,
      ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [hε g g.2]
  rw [Z2_res hLK] at hz
  obtain ⟨u, su, hu⟩ := Dual.mem_B2_of_degree (w := v) (Dual.isTwist_twist L.toSubgroup T) L'
    (fun x => by obtain ⟨k, hk⟩ := hd; rw [hk, mul_smul, hp])
    ⟨hz.1, fun a b c ha hb hc => by rw [e a ha]; exact hz.2 a b c ha hb hc⟩
  exact B2_anti (H := v.D ⊓ L' ⊓ L) (fun g hg => ⟨hg, hL' hg.2⟩)
    ((B2_res hLK ρ).2 ⟨u, su, fun a b ha hb => by rw [← e a ha.1]; exact hu a b ha hb⟩)

end ArtinSoluble.R.Local
