import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FundamentalSequence
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.Idempotent
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {H U : Subgroup (Γ p)} {χ χ' : Γ p → (Qp p)ˣ} {s t g : Γ p} {b b' : BdRScalarExtension p} {c c' h : Γ p → Qp p}
  {n : ℤ} {Ω Ω' : ℂ_[p]} {x : BdR p} {ι : Type} [Fintype ι]

theorem cts_component_mul (S : Set (Γ p)) (s : Γ p) (b : BdRScalarExtension p) : DeRhamContinuousOn S fun g => cp (s * g) b := by
  induction b using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using .const 0
  | tmul a b => simpa only [component_tmul, galois_deRham_conj, PadicHodge.W.sD_mul] using (DeRhamContinuousOn.const (al a)).mul (.orbit s (σD s b))
  | add x y a b => simpa only [map_add] using a.add b

structure IsBeCoboundary (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (b : BdRScalarExtension p) (c : Γ p → Qp p) : Prop where
  mem : b ∈ ee p
  eq : ∀ g ∈ H, ∀ s, al (χ g : Qp p) * cp (s * g) b - cp s b = al (c g)

theorem ex_iff : IsBeCoboundary H χ b c ↔ b ∈ ee p ∧ ∀ g ∈ H, c g • 1 = cob χ g b :=
  ⟨fun e => ⟨e.1, fun g hg => component_ext fun s => by simp [e.2 g hg]⟩, fun e => ⟨e.1, fun g hg s => by rw [← component_coboundary, ← e.2 g hg]; simp⟩⟩

theorem ex_B1 (h : c ∈ B1 H (ofChar χ)) : ∃ b, IsBeCoboundary H χ b c ∧ ∀ s, cp s b ∈ Fil p 0 :=
  let ⟨a, h⟩ := h
  ⟨algebraMap _ _ a, ⟨algebraMap_mem _ a, fun g hg s => by simp [h g hg, ofChar_apply]⟩, fun s => mem_of_eq (leadingTerm_zero_al a).mem (component_algebraMap a)⟩

theorem IsBeCoboundary.sum {b : ι → BdRScalarExtension p} {c : ι → Γ p → Qp p} (e : ∀ i, IsBeCoboundary H χ (b i) (c i)) : IsBeCoboundary H χ (∑ i, b i) (∑ i, c i) :=
  ⟨sum_mem fun i _ => (e i).1, fun g hg s => by simp [← (e _).2 g hg s, Finset.mul_sum]⟩

namespace IsBeCoboundary
variable (e : IsBeCoboundary H χ b c)
include e

theorem add (e' : IsBeCoboundary H χ b' c') : IsBeCoboundary H χ (b + b') (c + c') :=
  ⟨add_mem e.1 e'.1, fun g hg s => by simp only [map_add, Pi.add_apply]; linear_combination e.2 g hg s + e'.2 g hg s⟩
theorem sub (e' : IsBeCoboundary H χ b' c') : IsBeCoboundary H χ (b - b') (c - c') :=
  ⟨sub_mem e.1 e'.1, fun g hg s => by simp only [map_sub, Pi.sub_apply]; linear_combination e.2 g hg s - e'.2 g hg s⟩
theorem smul (a : Qp p) : IsBeCoboundary H χ (a • b) (a • c) :=
  ⟨Subalgebra.smul_mem _ e.1 a, fun g hg s => by simp only [component_smul, Pi.smul_apply, smul_eq_mul, map_mul]; linear_combination al a * e.2 g hg s⟩
theorem mono (l : U ≤ H) : IsBeCoboundary U χ b c := ⟨e.1, fun g hg => e.2 g (l hg)⟩

theorem fil (f : cp s b ∈ Fil p 0) (h : s⁻¹ * t ∈ H) : cp t b ∈ Fil p 0 :=
  (fil_smul_iff (χ (s⁻¹ * t)).ne_zero).1 (mem_of_eq (add_mem (leadingTerm_zero_al (c (s⁻¹ * t))).mem f) (by
    rw [← e.2 _ h s, mul_inv_cancel_left, sub_add_cancel]))

theorem b1 (f : ∀ s, cp s b ∈ Fil p 0) : c ∈ B1 H (ofChar χ) := by
  obtain ⟨a, rfl⟩ := exists_eq_smul_one_of_mem_ee e.1 f
  exact ⟨a, fun g hg => al.injective (by simp [← e.2 g hg 1, ofChar_apply])⟩

variable (ho : IsOpen (H : Set (Γ p)))
include ho

theorem germ (s : Γ p) : ∀ᶠ g in 𝓝 1, al (c g) = dd χ s g (cp s b) := by
  filter_upwards [ev_open ho, eventually_dd_component_eq_component_cob χ s b] with g hg h; rw [h, component_coboundary, e.2 g hg]
theorem inv (s : Γ p) : InvMod χ s 0 (cp s b) := (e.germ ho s).mono fun _ h => h ▸ (leadingTerm_zero_al _).mem

theorem z1 (hχ : IsChar H χ) : c ∈ Z1 H (ofChar χ) :=
  mem_cocycles_ofChar_iff.2 ⟨fun g hg k hk => al.injective (by
    rw [map_add, map_mul, ← e.2 _ (mul_mem hg hk) 1, ← e.2 g hg 1, ← e.2 k hk g, hχ.1 g hg k hk, Units.val_mul, map_mul, one_mul, one_mul]; ring),
    (AddMonoidHomClass.isometry_of_norm toPadicComplex₂ norm_toCp_eq).comp_continuousOn_iff.1 <|
    (((DeRhamContinuousOn.of (continuousOnInFiniteExtension_char ho hχ)).mul (cts_component_mul _ 1 b)).sub (.const (cp 1 b))).lead (n := 0) fun g hg => e.2 g hg 1 ▸ leadingTerm_zero_al _⟩

end IsBeCoboundary

structure Pole (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (s : Γ p) (n : ℤ) (b : BdRScalarExtension p) (c : Γ p → Qp p) (Ω : ℂ_[p]) : Prop where
  ex : IsBeCoboundary H χ b c
  neg : n < 0
  ld : HasLeadingTerm₂ n (cp s b) Ω
  ne : Ω ≠ 0
  only : ∀ t, s⁻¹ * t ∉ H → cp t b ∈ Fil p 0

theorem Pole.of_polar (hχ : IsChar H χ) {Z : BdRScalarExtension p} (z0 : ∀ g ∉ H, cp (s * g) Z = 0) (z1 : ∀ g ∈ H, al (χ g : Qp p) * cp (s * g) Z - x ∈ Fil p 0)
    (neg : n < 0) (ld : HasLeadingTerm₂ n x Ω) (ne : Ω ≠ 0) (hb : b ∈ ee p) (f : ∀ s, cp s b - cp s Z ∈ Fil p 0) : ∃ c, Pole H χ s n b c Ω := by
  have b0 : ∀ g ∉ H, cp (s * g) b ∈ Fil p 0 := fun g hg => by simpa [z0 g hg] using f (s * g)
  have b1 : ∀ g ∈ H, al (χ g : Qp p) * cp (s * g) b - x ∈ Fil p 0 := fun g hg =>
    mem_of_eq (add_mem (z1 g hg) (fil_smul (χ g) (f (s * g)))) (by ring)
  have : ∀ g ∈ H, ∃ a : Qp p, cob χ g b = a • 1 := fun g hg => exists_eq_smul_one_of_mem_ee (cob_mem_ee hb) ((mul_left_surjective s).forall.2 fun k => by
    rw [component_coboundary, mul_assoc]
    by_cases hk : k ∈ H
    · exact (fil_smul_iff (χ k).ne_zero).1 (mem_of_eq (sub_mem (b1 _ (mul_mem hk hg)) (b1 k hk))
        (by rw [hχ.1 k hk g hg, Units.val_mul, map_mul]; ring))
    · exact sub_mem (fil_smul _ (b0 _ (by rwa [H.mul_mem_cancel_right hg]))) (b0 k hk))
  choose! c hc using this
  exact ⟨c, ex_iff.2 ⟨hb, fun g hg => (hc g hg).symm⟩, neg, ld.congr (by simpa [char_one hχ] using b1 1 H.one_mem) neg, ne,
    fun t h => by simpa using b0 _ h⟩

theorem Pole.change (P : Pole H χ s n b c Ω) {a : Qp p} (a0 : a ≠ 0) (h : c' - a • c ∈ B1 H (ofChar χ)) :
    ∃ b', Pole H χ s n b' c' (toPadicComplex₂ a * Ω) := by
  obtain ⟨d, e, f⟩ := ex_B1 h
  exact ⟨d + a • b, by simpa using e.add (P.ex.smul a), P.neg, (P.ld.smul a).congr (by simpa using f s) P.neg,
    mul_ne_zero ((map_ne_zero _).2 a0) P.ne, fun t h => by simpa using add_mem (f t) (fil_smul a (P.only t h))⟩

theorem Pole.mul (P : Pole H χ s n b c Ω) (hg : g ∈ H) : Pole H χ (s * g) n ((χ g : Qp p) • b) ((χ g : Qp p) • c) Ω :=
  ⟨P.ex.smul _, P.neg, P.ld.congr (by rw [component_smul, P.ex.2 g hg]; exact (leadingTerm_zero_al _).mem) P.neg, P.ne, fun t h => by
    rw [mul_inv_rev, mul_assoc, H.mul_mem_cancel_left (inv_mem hg)] at h
    rw [component_smul]; exact fil_smul _ (P.only t h)⟩

theorem sum_sub_mem {F : AddSubgroup (BdR p)} (b : ι → BdRScalarExtension p) (i : ι) (h : ∀ j ≠ i, cp s (b j) ∈ F) : cp s (∑ j, b j) - cp s (b i) ∈ F := by
  classical
  rw [map_sum, ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]; exact sum_mem fun j hj => h j (Finset.ne_of_mem_erase hj)

theorem hasBePeriod_iff_exists_isBeCoboundary : HasBePeriod H (ofChar χ) ↔ ∃ b ≠ 0, IsBeCoboundary H χ b 0 := by
  simp only [hasBePeriod_iff_exists_coboundary_eq_zero, ex_iff, mem_ee_iff_mem_span_frobeniusInvariants, Pi.zero_apply, zero_smul, eq_comm (a := (0 : BdRScalarExtension p)), and_left_comm]

variable (ho : IsOpen (H : Set (Γ p))) (hχ : IsChar H χ)
include ho hχ

theorem exists_pole (neg : n < 0) (hw : wt χ s = -n) : ∃ b c Ω, Pole H χ s n b c Ω := by
  obtain ⟨x, Ω, i, ld, ne⟩ := exists_period ho hχ hw
  obtain ⟨X, rfl⟩ : ∃ X, cp s X = x := ⟨1 ⊗ₜ σD s⁻¹ x, by simp⟩
  obtain ⟨U, o, hU⟩ := ex_open ((ev_open ho).and (i.and (eventually_dd_component_eq_component_cob χ s X)))
  obtain ⟨ι, _, q, e, -, -, I⟩ := exists_induce (H := H) o (fun g hg => (hU g hg).1) s
  obtain ⟨z0, z1⟩ := I χ hχ (fun _ => X) _ rfl
  obtain ⟨b, hb, f⟩ := exists_mem_ee_component_sub_mem_fil (∑ i, (χ (q i) : Qp p) • ga (q i) (e * X))
  obtain ⟨c, h⟩ := Pole.of_polar hχ z0 (fun g hg => by
    obtain ⟨u, hu, _, -, -, e⟩ := z1 g hg
    rw [e, ← component_coboundary, ← (hU u hu).2.2, (hU u hu).2.1]; exact zero_mem _) neg ld ne hb f
  exact ⟨_, _, _, h⟩

theorem Pole.wt (P : Pole H χ s n b c Ω) : wt χ s = -n := (P.ex.inv ho s).wt ho hχ P.ld P.ne P.neg

theorem Pole.unique (P : Pole H χ s n b c Ω) (Q : Pole H χ s n b' c' Ω') : ∃ a, Ω' = toPadicComplex₂ a * Ω ∧ c' - a • c ∈ B1 H (ofChar χ) := by
  obtain ⟨a, h⟩ := (P.ex.inv ho s).ratio ho hχ P.ld P.ne P.neg (Q.ex.inv ho s)
  have e := Q.ex.sub (P.ex.smul a)
  refine ⟨a, Q.ld.unique ((P.ld.smul a).congr h P.neg), e.b1 fun t => ?_⟩
  by_cases m : s⁻¹ * t ∈ H
  · exact e.fil (by simpa) m
  · simpa using sub_mem (Q.only t m) (fil_smul a (P.only t m))

theorem IsBeCoboundary.mem_of_poles (e : IsBeCoboundary H χ b c) {M : Submodule (Qp p) (Γ p → Qp p)} (h0 : B1 H (ofChar χ) ≤ M)
    (h : ∀ s, cp s b ∉ Fil p 0 → ∀ n b c Ω, Pole H χ s n b c Ω → c ∈ M) : c ∈ M := by
  have : ∀ s, ∃ b' c', IsBeCoboundary H χ b' c' ∧ c' ∈ M ∧ cp s b - cp s b' ∈ Fil p 0 ∧ ∀ t, s⁻¹ * t ∉ H → cp t b' ∈ Fil p 0 := fun s => by
    by_cases f : cp s b ∈ Fil p 0
    · exact ⟨_, _, e.sub e, by simp [f]⟩
    obtain ⟨n, l, w⟩ : ∃ n : ℤ, n < 0 ∧ wt χ s = -n := by_contra fun k => f ((e.inv ho s).mem ho hχ fun n l w => absurd ⟨n, l, w⟩ k)
    obtain ⟨b', c', Ω, P⟩ := exists_pole ho hχ l w
    obtain ⟨a, k⟩ := (P.ex.inv ho s).ratio ho hχ P.ld P.ne P.neg (e.inv ho s)
    exact ⟨_, _, P.ex.smul a, M.smul_mem a (h s f _ _ _ _ P), by simpa, fun t m => by simpa using fil_smul a (P.only t m)⟩
  choose b' c' e' m f o using fun q : Γ p ⧸ H => this q.out
  have := H.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (Γ p ⧸ H)
  have E := e.sub (.sum e')
  refine (M.sub_mem_iff_left (sum_mem fun q _ => m q)).1 (h0 (E.b1 fun t => E.fil ?_ (QuotientGroup.eq.1 (QuotientGroup.out_eq' (t : Γ p ⧸ H)))))
  simpa only [map_sub, sub_sub_sub_cancel_right] using sub_mem (f t) (sum_sub_mem b' t fun q n => o q (t : Γ p ⧸ H).out (by
    rwa [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq']))

theorem IsBeCoboundary.order (e : IsBeCoboundary H χ b 0) (b0 : b ≠ 0) (s : Γ p) : ∃ n Ω, HasLeadingTerm₂ n (cp s b) Ω ∧ Ω ≠ 0 ∧ wt χ s = -n := by
  obtain ⟨n, Ω, l, ne⟩ := exists_hasLeadingTerm_ne_zero (mt (eq_zero_of_mem_ee_of_component_eq_zero (s := s) e.1) b0)
  exact ⟨n, Ω, l, ne, (IsPer.mod ((e.germ ho s).mono fun g h => h.symm.trans al.map_zero) (n + 1)).wt ho hχ l ne (by omega)⟩

theorem poles_independent {s : ι → Γ p} (hs : ∀ i j, (s i)⁻¹ * s j ∈ H → i = j) {n : ι → ℤ} {b : ι → BdRScalarExtension p} {c : ι → Γ p → Qp p} {Ω : ι → ℂ_[p]}
    (P : ∀ i, Pole H χ (s i) (n i) (b i) (c i) (Ω i)) {a : ι → Qp p} (ha : ∑ i, a i • c i ∈ B1 H (ofChar χ)) (a0 : a ≠ 0) :
    HasBePeriod H (ofChar χ) ∧ ∀ t, (∀ i, (s i)⁻¹ * t ∉ H) → ∃ j : ℕ, wt χ t = -j := by
  obtain ⟨i, a0⟩ := Function.ne_iff.1 a0
  obtain ⟨d, e, f⟩ := ex_B1 ha
  have E := (IsBeCoboundary.sum fun i => (P i).ex.smul (a i)).sub e
  rw [sub_self] at E
  have O : ∀ j t, (s j)⁻¹ * t ∉ H → cp t (a j • b j) ∈ Fil p 0 := fun j t h => by rw [component_smul]; exact fil_smul _ ((P j).only t h)
  have b0 : ∑ i, a i • b i - d ≠ 0 := sub_ne_zero.2 fun h => (P i).neg.not_ge ((P i).ld.le (P i).ne ((fil_smul_iff a0).1 (by
    simpa only [h, sub_sub_cancel, component_smul] using sub_mem (f (s i)) (sum_sub_mem (fun i => a i • b i) i fun j n => O j _ (mt (hs j i) n)))))
  refine ⟨hasBePeriod_iff_exists_isBeCoboundary.2 ⟨_, b0, E⟩, fun t h => ?_⟩
  obtain ⟨m, _, l, ne, w⟩ := E.order ho hχ b0 t
  lift m to ℕ using l.le ne (by rw [map_sub, map_sum]; exact sub_mem (sum_mem fun j _ => O j t (h j)) (f t))
  exact ⟨m, by simpa using w⟩

theorem eqOn_of_le (hχ' : IsChar H χ') (hw : ∀ s, ∃ k : ℕ, wt χ s = wt χ' s + k) (B : HasBePeriod H (ofChar χ)) (B' : HasBePeriod H (ofChar χ')) :
    Set.EqOn χ χ' H := by
  obtain ⟨b, b0, e⟩ := hasBePeriod_iff_exists_isBeCoboundary.1 B
  obtain ⟨b', b0', e'⟩ := hasBePeriod_iff_exists_isBeCoboundary.1 B'
  obtain ⟨y, hy, i⟩ := exists_inv_mem_ee_of_cob_eq_zero ho hχ e.1 b0 fun g hg => by rw [← (ex_iff.1 e).2 g hg]; exact zero_smul ..
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_mem_ee (mul_mem hy e'.1) fun s => by
    obtain ⟨n, _, l, ne, w⟩ := e.order ho hχ b0 s
    obtain ⟨n', _, l', -, w'⟩ := e'.order ho hχ' b0' s
    obtain ⟨x, hx, l⟩ := l.inv ne
    obtain rfl : x = cp s y := left_inv_eq_right_inv hx (by rw [mul_comm, ← map_mul, i, map_one])
    obtain ⟨k, h⟩ := hw s
    rw [w, w'] at h
    have : -n = -n' + k := mod_cast h
    rw [map_mul]; exact fil_le (l.mul l').mem (by omega)
  obtain rfl : b' = a • b := by rw [← smul_one_mul, ← ha, mul_right_comm, i, one_mul]
  exact fun g hg => Units.ext (al.injective (mul_right_cancel₀ (mt (eq_zero_of_mem_ee_of_component_eq_zero (s := 1 * g) e'.1) b0')
    (sub_left_injective (((e.smul a).2 g hg 1).trans (by rw [smul_zero]; exact (e'.2 g hg 1).symm)))))

end ArtinSoluble.P.DeRhamPeriods₂
