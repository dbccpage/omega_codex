import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
namespace ArtinSoluble.X.D10.UnramifiedCharacters₂
open Filter Topology ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime] {π : Form} {v : QPlace} {ω : GQ → ℂ_[p]} {G : Subgroup GQ} {φ a c y : GQ}

theorem exists_normal {s : Set GQ} (h : s ∈ 𝓝 1) : ∃ U : OpenNormalSubgroup GQ, ∀ g ∈ U, g ∈ s :=
  let ⟨_, a, b, c⟩ := mem_nhds_iff.1 h
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c).imp fun _ h _ m => a (h m)

theorem approx (o : IsOpen (G : Set GQ)) (h : v.IsFrob a) (m : y ∈ v.D) : ∃ j : ℕ, ∃ i ∈ v.I, y⁻¹ * (a ^ j * i) ∈ G := by
  obtain ⟨U, le⟩ := exists_normal (o.mem_nhds G.one_mem)
  obtain ⟨j, i, hi, e⟩ := h.generates (U := U.toSubgroup) U.isOpen m
  exact ⟨j, i, hi, le _ (QuotientGroup.eq.1 e)⟩

theorem deg_dvd (o : IsOpen (G : Set GQ)) (h : v.IsFrob a) (m : y ∈ G) {n : ℕ} (e : (a ^ n)⁻¹ * y ∈ v.I) : resDeg G v ∣ n := by
  let N := v.D ⊓ G ⊔ v.I
  let b : v.D := ⟨a, h.mem_D⟩
  have key (j : ℕ) (g : v.D) {i} (hi : i ∈ v.I) (e : g.1⁻¹ * (a ^ j * i) ∈ G) : b ^ j • ((1 : v.D) : _ ⧸ N.subgroupOf v.D) = g := QuotientGroup.eq.2 <| by
    simpa [Subgroup.mem_subgroupOf, mul_assoc, b] using N.mul_mem (Subgroup.mem_sup_right hi) (N.inv_mem (Subgroup.mem_sup_left
      (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem g.2) (mul_mem (pow_mem h.mem_D j) (v.I_le_D hi)), e⟩)))
  have := Nat.card_congr (MulAction.orbitZPowersEquiv b ((1 : v.D) : _ ⧸ N.subgroupOf v.D))
  rw [Nat.card_zmod, Nat.card_congr (Equiv.subtypeUnivEquiv (QuotientGroup.mk_surjective.forall.2 fun g => ?_))] at this
  · exact this.dvd.trans (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.1 (key n 1 e (by simpa)))
  obtain ⟨j, i, hi, e⟩ := approx o h g.2
  exact ⟨⟨_, Subgroup.npow_mem_zpowers b j⟩, key j g hi e⟩

theorem rel_pow (d : a ∈ v.D) {j : ℕ} (h : (a ^ j)⁻¹ * y ∈ v.I) (n : ℕ) : (a ^ (j * n))⁻¹ * y ^ n ∈ v.I := by
  induction n with
  | zero => simp
  | succ n ih => simpa [mul_add, pow_add, mul_assoc] using mul_mem (QPlace.conj_mem_I (inv_mem (pow_mem d j)) ih) h

theorem char_sq (o : IsOpen (G : Set GQ)) (ch : IsChar G .univ ω) (un : ∀ i ∈ G, i ∈ v.I → ω i = 1) (h : v.IsFrob a) (mφ : φ ∈ G)
    (f : (a ^ resDeg G v)⁻¹ * φ ∈ v.I) (m : y ^ 2 ∈ G) (j : ℕ) (e : (a ^ j)⁻¹ * y ∈ v.I) : ∃ n, j * 2 = resDeg G v * n ∧ ω (y ^ 2) = ω φ ^ n := by
  replace e := rel_pow h.mem_D e 2
  obtain ⟨n, k⟩ := deg_dvd o h m e
  have i := mul_mem (inv_mem (pow_mem mφ n)) m
  refine ⟨n, k, ?_⟩
  rw [← mul_inv_cancel_left (φ ^ n) (y ^ 2), ch.mul _ (pow_mem mφ n) _ i, PartialLFunctionIdentity.char_pow ch mφ, un _ i, mul_one]
  simpa [k, mul_assoc] using mul_mem (inv_mem (rel_pow h.mem_D f n)) e

theorem inert_one (pol : π.Polarised c) (ch : IsChar π.G .univ ω)
    (ae : ∀ᶠ v in almostAll, π.pl (c • v) = π.pl v → (∀ i ∈ π.G, i ∈ v.I → ω i = 1) ∧ ∀ φ, IsFrob π.G v φ → ω φ = 1)
    (fix : π.pl (c • v) = π.pl v) (inert : ∀ i ∈ v.I, c⁻¹ * i ∉ π.G) (un : ∀ i ∈ π.G, i ∈ v.I → ω i = 1) (fr : IsFrob π.G v φ) (two : ω φ ^ 2 = 1) :
    ω φ = 1 := by
  have o : IsOpen (π.G : Set GQ) := π.K.fixingSubgroup_isOpen
  have mem {y} (h : c⁻¹ * y ∈ π.G) : y ^ 2 ∈ π.G := by simpa [sq, mul_assoc] using mul_mem (mul_mem ((pol.field _).2 h) pol.sq) h
  have all {y} (h : c⁻¹ * y ∈ π.G) : ω (y ^ 2) = 1 := by
    by_contra ne
    have near : ∀ᶠ x in 𝓝 y, c⁻¹ * x ∈ π.G ∧ ω (x ^ 2) ≠ 1 := (((continuous_const_mul c⁻¹).tendsto y).eventually (o.mem_nhds h)).and
      (((continuous_pow 2).tendsto y).eventually ((ch.cont.continuousAt (o.mem_nhds (mem h))).eventually_ne ne))
    obtain ⟨U, le⟩ := exists_normal (((show Continuous fun u : GQ => y * u⁻¹ by fun_prop).tendsto' 1 y (by simp)).eventually near)
    obtain ⟨n, big⟩ := PartialLFunctionIdentity.ae_iff.1 ae
    obtain ⟨w, lt, -, hw⟩ := GQ.chebotarev (U := U.toSubgroup) U.isOpen y n
    obtain ⟨φ, fr⟩ := PartialLFunctionIdentity.exists_frob π w
    obtain ⟨a, ha, f⟩ := fr.2
    obtain ⟨m, ne⟩ : c⁻¹ * a ∈ π.G ∧ ω (a ^ 2) ≠ 1 := by simpa using le _ (hw a ha)
    obtain ⟨un, one⟩ := big w lt.le (PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨_, (pol.field _).2 m, by simpa [mul_smul] using QPlace.mem_D.1 ha.mem_D⟩)
    obtain ⟨n, -, e⟩ := char_sq o ch un ha fr.1 f (mem m) 1 (by simp)
    exact ne (by rw [e, one φ fr, one_pow])
  obtain ⟨g, hg, d⟩ := PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 fix
  obtain ⟨a, ha, f⟩ := fr.2
  obtain ⟨j, i, hi, m⟩ := approx o ha (y := g * c) ((mul_smul g c v).trans d)
  replace m : c⁻¹ * (a ^ j * i) ∈ π.G := by simpa [mul_assoc] using mul_mem ((pol.field (c⁻¹ * g * c)).1 (by simpa [mul_assoc] using hg)) m
  obtain ⟨n, k, e⟩ := char_sq o ch un ha fr.1 f (mem m) j (by simpa)
  obtain ⟨n, rfl | rfl⟩ := n.even_or_odd'
  · obtain rfl : j = resDeg π.G v * n := by linarith
    refine (inert _ (QPlace.conj_mem_I (pow_mem ha.mem_D (resDeg π.G v * n)) (mul_mem hi (inv_mem (rel_pow ha.mem_D f n)))) ?_).elim
    simpa [mul_assoc] using mul_mem m (inv_mem (pow_mem fr.1 n))
  · rwa [all m, pow_succ, pow_mul, two, one_pow, one_mul, eq_comm] at e

end ArtinSoluble.X.D10.UnramifiedCharacters₂
