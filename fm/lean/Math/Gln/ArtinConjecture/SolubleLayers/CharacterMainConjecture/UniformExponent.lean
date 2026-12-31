import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Divisibility

noncomputable section
namespace ArtinSoluble.C
open Iwasawa System Filter

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] [Algebra ℤ_[p] W] [CA.IsCNL W] [PComplete p W] [CharZero κ] [FaithfulSMul W κ] [IsAlgClosed κ]
  {Θ : ∀ (K : LimitField p) T, Iwasawa W (Cl K.toSubgroup T)}

theorem eq_zero_of_general (hT : IsLevel K T) (l : Dir p (Cl K.toSubgroup T)) {x : Iwasawa W (Cl K.toSubgroup T)}
    (h : ∀ χ : K.toSubgroup →* κˣ, IsCh T χ → (∀ g, l (toCl _ T g) = .ofAdd 1 → χ g ≠ 1 ∧ orderOf (χ g) = orderOf χ) → pt W T χ x = 0) : x = 0 := by
  have := zpFinite hT
  refine eq_zero_of_smooth (κ := κ) fun f₀ hf₀ => ?_
  obtain ⟨χ₀, h₀, rfl⟩ := hf₀.exists_isFiniteOrderClassCharacter_of_smooth hT
  obtain ⟨ν, o, hν⟩ := h₀.exists_lift
  have := ν.ker.isClosed_of_isOpen o
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_mem (p := p) ⟨ν.ker, o⟩
  let G := (Cl K.toSubgroup T ⧸ ν.ker) × Multiplicative ℤ_[p]
  let π : Cl K.toSubgroup T →ₜ* G := .prod ⟨QuotientGroup.mk' _, continuous_quot_mk⟩ l
  let j : Multiplicative ℤ_[p] →ₜ* G := .inr _ _
  have pow : ∀ g (k : ℕ), p ^ n ∣ k → π (g ^ k) = pw G (l g).toAdd (j (.ofAdd k)) := by
    rintro g _ ⟨k, rfl⟩
    rw [← map_padicPow₂, padicPower_ofAdd]
    exact Prod.ext ((QuotientGroup.eq_one_iff _).2 (by rw [pow_mul]; exact ν.ker.pow_mem (hn g) k))
      ((map_pow l _ _).trans (congrArg Multiplicative.ofAdd (nsmul_eq_mul' (l g).toAdd _)))
  have z : push W π x = 0 := (isPrimitive_euler W (l := .snd _ _) (g := j (.ofAdd (p ^ n : ℕ)))
      (show Multiplicative.ofAdd ((p ^ n : ℕ) : ℤ_[p]) ≠ 1 by simp [(Fact.out : p.Prime).ne_zero])).mem_nonZeroDivisors.1 _ <| eq_zero_of_smooth (κ := κ) fun f hf => by
    rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
    intro ne
    obtain ⟨χ, hχ, e⟩ := (hf.push π).exists_isFiniteOrderClassCharacter_of_smooth hT
    have v : ∀ g (k : ℕ), p ^ n ∣ k → (χ g ^ k = 1 ↔ f (1 - of W (pw G (l (toCl _ T g)).toAdd (j (.ofAdd k)))) = 0) := fun g k d => by
      rw [← pow _ _ d, ← map_pow, ← map_pow, ← Units.val_eq_one, ← hχ.pt_of (W := W), ← e, map_sub, sub_eq_zero, eq_comm]; simp
    refine (DFunLike.congr_fun e x).trans (h χ hχ fun g hg => ?_)
    have vg := v g
    simp only [hg, toAdd_ofAdd, padicPow_one₂] at vg
    have n1 : χ g ^ p ^ n ≠ 1 := fun k => ne ((vg _ dvd_rfl).1 k)
    obtain ⟨i, hi⟩ := (exists_orderOf_eq_prime_pow_iff (x := χ g)).2 (hχ.pow_eq.imp fun _ e => by exact DFunLike.congr_fun e g)
    have d : p ^ n ∣ orderOf (χ g) := hi ▸ pow_dvd_pow p (le_of_not_ge fun k => n1 (orderOf_dvd_iff_pow_eq_one.1 (hi ▸ pow_dvd_pow p k)))
    exact ⟨fun k => n1 (by simp [k]), Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (apply_pow_orderOf χ g))
      (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun y => (v y _ d).2
        (zero_dvd_iff.1 ((vg _ d).1 (pow_orderOf_eq_one _) ▸ map_dvd f (euler_one_sub_dvd_one_sub_padicPow W _ _)))))⟩
  have := QuotientGroup.discreteTopology o
  obtain ⟨f, -, e, -⟩ := exists_smooth W (G := G) ((QuotientGroup.kerLift ν).comp (.fst _ _)) (OpenSubgroup.prod ⟨⊥, isOpen_discrete _⟩ ⊤)
    fun g hg => (congrArg (QuotientGroup.kerLift ν) (show g.1 = 1 from hg.1)).trans (map_one _)
  rw [← h₀.eq_pt (f.comp (push W π)) fun g => by rw [AlgHom.comp_apply, push_of, e, ← hν]; rfl, AlgHom.comp_apply, z, map_zero]

variable (p κ) in
theorem exists_char (n : ℕ) : ∃ ν : Multiplicative ℤ_[p] →* κˣ, orderOf (ν (.ofAdd 1)) = p ^ n ∧ ∀ x, ν x ^ p ^ n = 1 := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (p ^ n)
  have hu := hz.isUnit_unit (NeZero.ne _)
  refine ⟨((AddChar.zmodChar _ hu.pow_eq_one).compAddMonoidHom (PadicInt.toZModPow n).toAddMonoidHom).toMonoidHom, ?_, fun x => ?_⟩
  · have := AddChar.zmodChar_apply' hu.pow_eq_one 1
    rw [Nat.cast_one, pow_one] at this
    simp [this, ← hu.eq_orderOf]
  · exact (pow_right_comm _ _ _).trans (by rw [hu.pow_eq_one, one_pow])

theorem Zeta.C8_3 (H : Zeta E K κ Θ) (hS : IsLevel K S) : ∃ (U : Set (Place p)) (a : ℤ_[p]ˣ), IsLevel K U ∧
    (∀ w ∈ U \ pPlaces p, w.IsDeep K) ∧ ∀ T, IsLevel K T → U ⊆ T → (∀ w ∈ T \ S, w.IsDeep K) → DenseExp E K κ Θ a T := by
  have pp := (Fact.out : p.Prime)
  obtain ⟨U, l, m, hU, dU, mS, two⟩ := exists_two_directions_ordinary H.odd H.le hS
  choose ν ν1 ν2 using fun n => exists_char p κ (n + 1)
  let ψ := fun n => ((ν n).comp m.toMonoidHom).comp (toCl K.toSubgroup U).toMonoidHom
  have ch : ∀ n, IsCh U (ψ n) := fun n => .of_cl hU _ fun _ => ν2 n _
  have o1 : ∀ n g, m (toCl _ U g) = .ofAdd 1 → orderOf (ψ n g) = p ^ (n + 1) := fun n g e => (congrArg (fun x => orderOf (ν n x)) e).trans (ν1 n)
  have o2 : ∀ n, orderOf (ψ n) = p ^ (n + 1) := fun n => by
    obtain ⟨g, -, e⟩ := mS _ (hS.pPlaces_subset E.v_mem)
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun _ => ν2 n _)) (o1 n g e ▸ orderOf_dvd_of_pow_eq_one (apply_pow_orderOf _ g))
  have ne : ∀ n, ψ n ≠ 1 := fun n e => by simpa [pp.ne_one] using (o2 n).symm.trans (orderOf_eq_one_iff.2 e)
  choose b hb using fun n => H.C8_1 ⟨ne n, fun D hD => by obtain ⟨_, h, -, a, -, -, e⟩ := two D hD; exact ⟨h, a, by rw [o1 n h e, o2]⟩⟩
    ⟨ch n, fun w hw t => dU w ⟨hw, fun k => by
      obtain ⟨g, a, e⟩ := mS w (hS.pPlaces_subset k)
      simpa [t g a, pp.ne_one] using (o1 n g e).symm⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], Tendsto (fun n => (b n : ℤ_[p])) (hyperfilter ℕ) (nhds a) := ⟨_, ((hyperfilter ℕ).map _).le_nhds_lim⟩
  have cong : ∀ k : ℕ, ∃ n, (p : ℤ_[p]) ^ k ∣ a - b n ∧ k ≤ n := fun k =>
    (((ha.const_sub a).eventually ((IsFiniteZpModule.isClopen_dvd k).2.mem_nhds (by simp))).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop k))).exists
  have ua : IsUnit a := by
    by_contra n
    obtain ⟨i, d, -⟩ := cong 1
    rw [pow_one, dvd_sub_right ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 n)), ← PadicInt.norm_lt_one_iff_dvd] at d
    exact (hb i).1 (by simpa using d)
  refine ⟨U, ua.unit, hU, dU, fun T hT k dT x hx => eq_zero_of_general (κ := κ) hT (l.comp (Cl.map le_rfl k)) fun χ h gen => ?_⟩
  simp only [ContinuousMonoidHom.comp_toFun, map_toCl, inclusion_self] at gen
  obtain ⟨r, hr⟩ := h.orderOf_eq
  obtain ⟨n, d, le⟩ := cong r
  have hV : IsLevel K (U ∪ {w ∈ T | ¬ TrivOn χ w.I}) := hU.union ⟨fun g hg w hw => ⟨hT.stable g hg w hw.1, fun t => hw.2 fun x hx => by
    simpa using t ((⟨g, hg⟩ : K.toSubgroup) * x * ⟨g, hg⟩⁻¹) (Place.mem_I_smul.2 (by simpa [mul_assoc] using hx))⟩,
    hT.finite.subset (Set.image_mono fun _ h => h.1)⟩
  have z : ∀ g, m (toCl _ U g) = 1 → ψ n g = 1 := fun g e => (congrArg (ν n) e).trans (map_one _)
  refine hx χ (b n) h (H.exp_of_apart ⟨⟨hV, h.isOpen, h.pow_eq, fun w hw => by_contra fun t => t (h.unr w fun a => hw (.inr ⟨a, t⟩))⟩,
    ?_, fun D hD => ?_, fun w hw nd => ?_⟩ ⟨(ch n).mono hV Set.subset_union_left, ne n, fun D hD => ?_, fun w hw nd => ?_⟩
    (by rw [hr, o2]; exact pow_dvd_pow p (by omega)) (hb n)) (by simpa [hr] using d)
  · obtain ⟨g, _, -, -, e, -⟩ := two _ (.inl rfl)
    exact fun k => (gen g e).1 (by simp [k])
  · obtain ⟨g, _, a, -, e, e', -⟩ := two D hD
    exact ⟨g, a, z g e', (gen g e).2⟩
  · by_cases c : w ∈ U
    · obtain ⟨g, _, a, -, e, e', -⟩ := two _ (.inr ⟨w, by_contra fun k => nd (dU w ⟨c, k⟩), rfl⟩)
      exact ⟨g, a, z g e', (gen g e).1⟩
    · obtain ⟨g, a, e⟩ := not_forall₂.1 (hw.resolve_left c).2
      exact ⟨g, w.I_le_D a, (ch n).unr w c g a, e⟩
  · obtain ⟨g, y, a, a', e, e', ey⟩ := two D hD
    have := NeZero.of_pos h.orderOf_pos
    obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.iff_orderOf.2 (gen g e).2).eq_pow_of_mem_rootsOfUnity (apply_pow_orderOf χ y⁻¹)
    exact ⟨y * g ^ i, D.mul_mem a' (D.pow_mem a i), by simp [hi], by simp [z g e', o1 n y ey, o2]⟩
  · obtain ⟨g, a, e⟩ := mS w (by_contra fun c => nd (dT w ⟨hw.elim (k ·) (·.1), c⟩))
    refine ⟨g ^ orderOf χ, w.D.pow_mem a _, by simp [apply_pow_orderOf], ?_⟩
    rw [map_pow, Ne, ← orderOf_dvd_iff_pow_eq_one, o1 n g e, hr, Nat.pow_dvd_pow_iff_le_right pp.one_lt]; omega

theorem Zeta.C9 (H : Zeta E K κ Θ) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (hS : IsLevel K S) : ∃ a : ℤ_[p]ˣ,
    ∀ T, IsLevel K T → (∀ w ∈ T \ S, w.IsDeep K) → Associated (Θ K T) (push W (pw _ (a : ℤ_[p])) (xi W E K T)) := by
  have sx := isSys_xi W H.odd H.le
  obtain ⟨U₁, a, h1, d1, dn⟩ := H.C8_3 hS
  obtain ⟨U₂, h2, d2, prim⟩ := exists_primitive W H.odd H.le
  obtain ⟨U₃, l, m, h3, d3, -, two⟩ := exists_two_directions_ordinary H.odd H.le hS
  obtain ⟨U₄, h4, d4, ex⟩ := exists_exact W H.odd H.le (IsCh.one (κ := κ) hS) (by simp)
  have dvd : ∀ n T, nPrimes K.toSubgroup T = n → Ample K.toSubgroup T → (∀ w ∈ T \ S, w.IsDeep K) → U₁ ⊆ T → U₂ ⊆ T → U₃ ⊆ T →
      push W (pw _ (a : ℤ_[p])) (xi W E K T) ∣ Θ K T := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    rintro T rfl am d k1 k2 k3
    obtain ⟨g, h, eg, eh, a1, a2, a3⟩ := two _ (.inl rfl)
    refine H.dvd_step mu am (dn T am.level k1 d) ((am.chain h2 k2).isPrimitive sx prim)
      ⟨g, h, eg, eh, l.comp (Cl.map le_rfl k3), m.comp (Cl.map le_rfl k3), by simp [a1, a2, a3]⟩ fun w hw w1 w2 => ?_
    have sub : ∀ {U}, IsLevel K U → (∀ w ∈ U \ pPlaces p, w.IsDeep K) → U ⊆ T → U ⊆ T \ w.prime K :=
      fun h d k v hv => ⟨k hv, fun e => w2 (d w ⟨prime_subset h.stable hv (mem_prime_comm e), w1⟩)⟩
    refine ih _ (Set.ncard_lt_ncard ⟨Set.image_mono Set.diff_subset, fun hs => ?_⟩ (finite_primes am.level.toIsPrimeSet le_rfl)) _ rfl
      (am.sdiff w1 w2) (fun v hv => d v ⟨hv.1.1, hv.2⟩) (sub h1 d1 k1) (sub h2 d2 k2) (sub h3 d3 k3)
    obtain ⟨v, hv, e⟩ := hs ⟨w, hw, rfl⟩
    exact hv.2 (e ▸ v.mem_prime_self _)
  refine ⟨a, fun T hT d => ?_⟩
  obtain ⟨V, k, am, dV⟩ := exists_ample H.odd H.le ((((hT.union h1.toIsPrimeSet).union h2.toIsPrimeSet).union h3.toIsPrimeSet).union h4.level.toIsPrimeSet)
  simp only [Set.union_subset_iff] at k
  obtain ⟨⟨⟨⟨k, k1⟩, k2⟩, k3⟩, k4⟩ := k
  refine (am.chain hT k).associated (H.sys K le_rfl) (sx.pw a) ((H.pole K le_rfl V am.level).associated (κ := κ) am.level _
    (fun h => ex ((am.chain h4.level k4).dvd sx h4 (by simpa using h))) (dvd _ V rfl am (fun w hw => by_contra fun n => n (dV w ⟨hw.1, ?_⟩)) k1 k2 k3))
  have np : w ∉ pPlaces p := fun h => hw.2 (hS.pPlaces_subset h)
  rintro ((((h | h) | h) | h) | h) <;> apply n
  exacts [d w ⟨h, hw.2⟩, d1 w ⟨h, np⟩, d2 w ⟨h, np⟩, d3 w ⟨h, np⟩, d4 w ⟨h, hw.2⟩]

end ArtinSoluble.C
