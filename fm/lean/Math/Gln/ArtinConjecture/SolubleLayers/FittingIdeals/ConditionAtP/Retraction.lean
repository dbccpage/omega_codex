import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FixedVectors
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.MaximalProPKernel
namespace ArtinSoluble.R.Local
open DiscreteCohomology

theorem exists_form {q : ℕ} [NeZero q] {A : Type} [AddCommGroup A] (hA : ∀ a : A, q • a = 0) {x : A} (hx : x ≠ 0) :
    ∃ φ : A →+ ZMod q, φ x ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c : A →+ AddCircle (1 : ℚ), c x ≠ 0 :=
    CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  have ho := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (NeZero.pos q)
  let Z := AddSubgroup.zmultiples ((1 / q : ℚ) : AddCircle (1 : ℚ))
  let e : Z ≃+ ZMod q := addEquivOfAddCyclicCardEq (by rw [Nat.card_zmultiples, ho, Nat.card_zmod])
  have hm : ∀ a, c a ∈ Z := fun a => by
    obtain ⟨m, -, h⟩ := (AddCircle.nsmul_eq_zero_iff (u := c a) (NeZero.pos q)).1 (by rw [← map_nsmul, hA, map_zero])
    refine ⟨m, ?_⟩
    rw [← h]; dsimp only; rw [← AddCircle.coe_zsmul]; congr 1; simp [div_eq_mul_inv]
  exact ⟨e.toAddMonoidHom.comp (c.codRestrict Z hm), by simpa using hc⟩

variable {G : Type} [Group G] [TopologicalSpace G] {K D : Subgroup G} {R : Type} [CommRing R]
  {V M Q : Type} [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
  {ρV : Representation R K V} {ρM : Representation R K M} {ρQ : Representation R K Q}
  {i : V →ₗ[R] M} {π : M →ₗ[R] Q}

theorem map_mem_Z1 {f : V →ₗ[R] M} (hf : ∀ g x, f (ρV g x) = ρM g (f x)) {h : K → V} (hh : h ∈ Z1 ρV D) :
    (fun g => f (h g)) ∈ Z1 ρM D :=
  ⟨hh.1.comp₂ hh.1 fun x _ => f x, fun a b ha hb => by simp [hh.2 a b ha hb, hf]⟩

omit [TopologicalSpace G] in
theorem map_B1 {f : V →ₗ[R] M} (hf : ∀ g x, f (ρV g x) = ρM g (f x)) {h : K → V} (hh : h ∈ B1 ρV D) :
    (fun g => f (h g)) ∈ B1 ρM D := by
  obtain ⟨m, hm⟩ := hh
  exact ⟨f m, fun a ha => by simp [hm a ha, hf]⟩

theorem Short.lift (S : Short ρV ρM ρQ i π) (hM : Smooth ρM) {y : K → M} (hy : SmoothOn D y)
    (h : (fun g => π (y g)) ∈ B1 ρQ D) :
    ∃ (u : K → V) (m : M), SmoothOn D u ∧ ∀ g : K, (g : G) ∈ D → i (u g) = y g - (ρM g m - m) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, rfl⟩ := S.surj x
  have : ∀ g : K, (g : G) ∈ D → ∃ u, i u = y g - (ρM g m - m) := fun g hg =>
    (S.exact _).1 (by simp only [map_sub, S.π_comm]; exact sub_eq_zero.2 (hx g hg))
  choose! u hu using this
  obtain ⟨U, hU⟩ := hy.comp₂ (B1_le_Z1 (H := D) hM (x := fun g => ρM g m - m) ⟨m, fun _ _ => rfl⟩).1 (· - ·)
  exact ⟨u, m, ⟨U, fun a b ha hb h => S.inj (by rw [hu (a * b) (D.mul_mem ha hb), hu a ha]; exact hU a b ha hb h)⟩, hu⟩

theorem Short.mem_B2 (S : Short ρV ρM ρQ i π) (hM : Smooth ρM) {y : K → M} (hy : SmoothOn D y)
    (h : (fun g => π (y g)) ∈ B1 ρQ D) {z : K → K → V}
    (hz : ∀ a b : K, (a : G) ∈ D → (b : G) ∈ D → i (z a b) = ρM a (y b) - y (a * b) + y a) : z ∈ B2 ρV D := by
  obtain ⟨u, m, su, hu⟩ := S.lift hM hy h
  refine ⟨u, su, fun a b ha hb => S.inj ?_⟩
  simp only [hz a b ha hb, map_add, map_sub, S.i_comm, hu a ha, hu b hb, hu (a * b) (D.mul_mem ha hb), map_mul,
    Module.End.mul_apply]
  abel

theorem Short.exists_Z1_lift_of_mem_B1 (S : Short ρV ρM ρQ i π) (hM : Smooth ρM) {y : K → M} (hy : y ∈ Z1 ρM D)
    (h : (fun g => π (y g)) ∈ B1 ρQ D) :
    ∃ u ∈ Z1 ρV D, ∃ m, ∀ g : K, (g : G) ∈ D → i (u g) = y g - (ρM g m - m) := by
  obtain ⟨u, m, su, hu⟩ := S.lift hM hy.1 h
  refine ⟨u, ⟨su, fun a b ha hb => S.inj ?_⟩, m, hu⟩
  simp only [hy.2 a b ha hb, map_add, map_sub, S.i_comm, hu a ha, hu b hb, hu (a * b) (D.mul_mem ha hb), map_mul,
    Module.End.mul_apply]
  abel

theorem Short.h1 (S : Short ρV ρM ρQ i π) (hM : Smooth ρM) (hV : Z1 ρV D ≤ B1 ρV D) (hQ : Z1 ρQ D ≤ B1 ρQ D) :
    Z1 ρM D ≤ B1 ρM D := by
  intro y hy
  obtain ⟨u, hu, m, e⟩ := S.exists_Z1_lift_of_mem_B1 hM hy (hQ (map_mem_Z1 S.π_comm hy))
  obtain ⟨x, hx⟩ := hV hu
  refine ⟨i x + m, fun g hg => ?_⟩
  rw [← sub_add_cancel (y g) (ρM g m - m), ← e g hg, hx g hg]
  simp only [map_sub, map_add, S.i_comm]; abel

section
variable {q : ℕ}

theorem character_smul_mem_Z1 [Module (ZMod q) V] {ν : K → ZMod q} (hν : ν ∈ Z1 (triv K q) D) {x : V} (hx : x ∈ Z0 ρV D) :
    (fun g => ν g • x) ∈ Z1 ρV D :=
  ⟨hν.1.comp₂ hν.1 fun t _ => t • x, fun a b ha hb => by simp [hν.2 a b ha hb, ZMod.map_smul, hx a ha, add_smul]⟩

theorem IsDual.exists_sub (hD : IsDual K D q) (hq : ∀ x : Q, q • x = 0) (hQ : Z1 ρQ D ≤ B1 ρQ D) {x : Q}
    (hx : x ∈ Z0 ρQ D) : ∃ g : K, (g : G) ∈ D ∧ ∃ m, x = ρQ g m - m := by
  have : Module (ZMod q) Q := AddCommGroup.zmodModule hq
  obtain ⟨ν, hν, t, ht, h1⟩ := hD.char
  obtain ⟨m, hm⟩ := hQ (character_smul_mem_Z1 hν hx)
  exact ⟨t, ht, m, by simpa [h1] using hm t ht⟩

theorem IsDual.eq_zero_of_mem_aug [NeZero q] (hD : IsDual K D q) (S : Short ρV ρM ρQ i π) (hM : Smooth ρM)
    (hq : ∀ x : M, q • x = 0) (hV : TrivialOn ρV D) (hQ : Z1 ρQ D ≤ B1 ρQ D) {x : V} (hx : i x ∈ aug ρM D) :
    x = 0 := by
  have : Module (ZMod q) M := AddCommGroup.zmodModule hq
  have hs : ∀ (t : ZMod q) (m : M), t • m = t.val • m := fun t m => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_zmod_val]
  obtain ⟨ξ, hZ, hξ⟩ := hD.order
  obtain ⟨y, sy, hy⟩ := hD.detect R M ρM hM hq (fun a b => ξ a b • i x)
    ⟨hZ.1.comp₂ hZ.1 fun t _ => t • i x, fun a b d ha hb hd => by
      simp only [ZMod.map_smul, ← S.i_comm, hV a ha, ← add_smul, hZ.2 a b d ha hb hd, Representation.trivial_apply]⟩
    fun a b => by rw [hs]; exact nsmul_mem hx _
  simp only [hs] at hy
  obtain ⟨u, su, hu⟩ := S.mem_B2 (z := fun a b => (ξ a b).val • x) hM sy
    (hQ ⟨sy.comp₂ sy fun x _ => π x, fun a b ha hb => by
      have := congrArg π (hy a b ha hb)
      simp only [map_nsmul, S.exact.apply_apply_eq_zero, smul_zero, map_add, map_sub, S.π_comm] at this
      linear_combination (norm := module) this⟩)
    fun a b ha hb => by rw [map_nsmul]; exact hy a b ha hb
  by_contra h0
  obtain ⟨φ, hφ⟩ := exists_form (q := q) (fun v : V => S.inj (by rw [map_nsmul, hq, map_zero])) h0
  refine hφ (hξ _ ⟨fun g => φ (u g), su.comp₂ su fun x _ => φ x, fun a b ha hb => ?_⟩)
  simpa [hV a ha] using congrArg φ (hu a b ha hb)
end

theorem finite_values [IsTopologicalGroup G] [CompactSpace G] {α : Type} {x : K → α} (hx : SmoothOn D x) :
    (x '' {g | (g : G) ∈ D}).Finite := by
  obtain ⟨U, hU⟩ := hx
  refine (Set.finite_iUnion (f := fun t : G ⧸ U.toSubgroup => x '' {g | (g : G) ∈ D ∧ ((g : G) : G ⧸ U.toSubgroup) = t})
    fun t => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simpa using (hU a (a⁻¹ * b) ha.1 (D.mul_mem (D.inv_mem ha.1) hb.1) (QuotientGroup.eq.1 (ha.2.trans hb.2.symm))).symm
  · rintro _ ⟨a, ha, rfl⟩
    exact Set.mem_iUnion.2 ⟨_, a, ⟨ha, rfl⟩, rfl⟩

theorem Short.exists_obstruction [IsTopologicalGroup G] [CompactSpace G] (S : Short ρV ρM ρQ i π) (hM : Smooth ρM)
    {x : K → Q} (hx : x ∈ Z1 ρQ D) :
    ∃ z ∈ Z2 ρV D, ∀ D' ≤ D, z ∈ B2 ρV D' → ∃ y ∈ Z1 ρM D', ∀ g, π (y g) = x g := by
  choose s hs using S.surj
  have : ∀ a b : K, (a : G) ∈ D → (b : G) ∈ D → ∃ z, i z = ρM a (s (x b)) - s (x (a * b)) + s (x a) :=
    fun a b ha hb => (S.exact _).1 (by simp only [map_add, map_sub, S.π_comm, hs, hx.2 a b ha hb]; abel)
  choose! z hz using this
  obtain ⟨U, hU⟩ := hx.1
  obtain ⟨U', hU'⟩ := hM.finite ((finite_values hx.1).image s)
  have mm : ∀ {a b : K}, (a : G) ∈ D → (b : G) ∈ D → ((a * b : K) : G) ∈ D := D.mul_mem
  refine ⟨z, ⟨⟨U ⊓ U', fun a b u v ha hb hu hv h h' => S.inj ?_⟩, fun a b c ha hb hc => S.inj ?_⟩, ?_⟩
  · have e : a * u * (b * v) = a * b * (b⁻¹ * u * b * v) := by group
    rw [hz _ _ (mm ha hu) (mm hb hv), hz a b ha hb, hU a u ha hu h.1, hU b v hb hv h'.1, e,
      hU (a * b) (b⁻¹ * u * b * v) (mm ha hb) (mm (mm (mm (D.inv_mem hb) hu) hb) hv)
        (U.mul_mem (U.isNormal'.conj_mem' u h.1 b) h'.1),
      map_mul, Module.End.mul_apply, hU' u h.2 _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩]
  · simp only [map_add, S.i_comm, hz _ _ (mm ha hb) hc, hz a b ha hb, hz b c hb hc, hz _ _ ha (mm hb hc), map_sub,
      map_mul, Module.End.mul_apply, mul_assoc]
    abel
  · rintro D' hD ⟨u, su, hu⟩
    refine ⟨fun g => s (x g) - i (u g), ⟨(hx.1.anti hD).comp₂ su fun a b => s a - i b, fun a b ha hb => ?_⟩,
      by simp [hs, S.exact.apply_apply_eq_zero]⟩
    have := hz a b (hD ha) (hD hb)
    simp only [hu a b ha hb, map_add, map_sub, S.i_comm] at this ⊢
    linear_combination (norm := module) this

theorem h1_inf [IsTopologicalGroup G] [CompactSpace G] {p : ℕ} [Fact p.Prime] {P L : Subgroup G} (hDP : D ⊓ K ≤ P)
    (hL : IsGalPExt p P L) (hp : ∀ x : Q, p • x = 0) (hsm : ∀ x, ∃ L, IsGalPExt p P L ∧ x ∈ Z0 ρQ L)
    (hQ : Z1 ρQ D ≤ B1 ρQ D) : Z1 ρQ (D ⊓ L) ≤ B1 ρQ (D ⊓ L) := by
  classical
  intro x hx
  have : Module (ZMod p) Q := AddCommGroup.zmodModule hp
  let Γ := D.subgroupOf K
  let j : Γ →* G := K.subtype.comp Γ.subtype
  have hP : ∀ g : Γ, j g ∈ P := fun g => hDP ⟨g.2, g.1.2⟩
  let σ : Representation (ZMod p) Γ Q := toZModRepresentation p (R := R) (ρQ.comp Γ.subtype)
  let U := L.comap j
  let y : Γ → Q := fun g => x g
  have hy : ∀ a ∈ U, ∀ b ∈ U, y (a * b) = y a + σ a (y b) := fun a ha b hb => hx.2 a b ⟨a.2, ha⟩ ⟨b.2, hb⟩
  have hy1 : y 1 = 0 := (Z1.map_one hx :)
  let Z : Subgroup Γ :=
    { carrier := {g | g ∈ U ∧ y g = 0}
      one_mem' := ⟨one_mem _, hy1⟩
      mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by simp [hy _ ha.1 _ hb.1, ha.2, hb.2]⟩
      inv_mem' ha := ⟨inv_mem ha.1, by simpa [hy1, ha.2] using (hy _ (inv_mem ha.1) _ ha.1).symm⟩ }
  obtain ⟨O, hO⟩ : ∃ O : OpenNormalSubgroup G, O.toSubgroup.comap j ≤ Z.normalCore := by
    obtain ⟨O, hO⟩ := hx.1
    obtain ⟨O', hO'⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      ⟨L.isClosed_of_isOpen hL.isOpen, hL.isOpen⟩ L.one_mem
    refine ⟨O ⊓ O', Subgroup.normal_le_normalCore.2 fun g hg => ⟨hO' hg.2, ?_⟩⟩
    simpa [Z1.map_one hx] using hO 1 g (one_mem _) ⟨g.2, hO' hg.2⟩ hg.1
  have : (O.toSubgroup.comap j).FiniteIndex := by
    rw [← QuotientGroup.ker_mk' O.toSubgroup, MonoidHom.comap_ker]; infer_instance
  have : Z.normalCore.FiniteIndex := Subgroup.finiteIndex_of_le hO
  have hZ : ∀ g : Γ, ∃ n, g ^ p ^ n ∈ Z := by
    have : Z.FiniteIndex := Subgroup.finiteIndex_of_le Z.normalCore_le
    intro g
    have ev : ∀ L, IsGalPExt p P L → ∀ᶠ n in Filter.atTop, j (g ^ p ^ n) ∈ L := fun L hL => by
      obtain ⟨n, hn⟩ := hL.pow_mem
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [map_pow, pow_add, pow_mul]; exact pow_mem (hn _ (hP g)) _
    obtain ⟨n, h1, h2⟩ := ((ev L hL).and (Filter.eventually_all.2 fun t : Γ ⧸ Z =>
      show ∀ᶠ n in Filter.atTop, σ (g ^ p ^ n) (y t.out) = y t.out from by
        obtain ⟨L', hL', h⟩ := hsm (y t.out)
        exact (ev L' hL').mono fun n hn => h _ hn)).exists
    refine ⟨n + 1, ?_⟩
    rw [pow_succ, pow_mul]
    generalize g ^ p ^ n = h at h1 h2
    have h3 : ∀ u ∈ U, σ h (y u) = y u := fun u hu => by
      obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z u
      simpa [hz, hy u hu z z.2.1, z.2.2] using h2 u
    have h4 : ∀ k, y (h ^ k) = k • y h := fun k => by
      induction k with
      | zero => simpa using hy1
      | succ k ih => rw [pow_succ', hy h h1 _ (U.pow_mem h1 k), h3 _ (U.pow_mem h1 k), ih, succ_nsmul']
    exact ⟨U.pow_mem h1 _, (h4 p).trans (hp _)⟩
  have hN : ∀ g : Γ, ∃ n, g ^ p ^ n ∈ Z.normalCore := fun g => by
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun t : Γ ⧸ Z.normalCore =>
      show ∀ᶠ n in Filter.atTop, t.out ^ p ^ n ∈ Z from by
        obtain ⟨n, hn⟩ := hZ t.out
        filter_upwards [Filter.eventually_ge_atTop n] with m hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [pow_add, pow_mul]; exact pow_mem hn _).exists
    refine ⟨n, fun b => ?_⟩
    rw [← conj_pow]
    generalize b * g * b⁻¹ = h
    refine (Z.mul_mem_cancel_left (inv_mem (hn h))).1 (Z.normalCore_le (QuotientGroup.eq.1 ?_))
    simp
  obtain ⟨m, hm⟩ := coboundary_subgroup σ Z.normalCore hN (fun z hz h0 => by
    obtain ⟨z', rfl⟩ : ∃ z' : K → Q, z' ∘ Subtype.val = z := Subtype.val_injective.surjective_comp_right z
    have hz' : ∀ a b : K, (a : G) ∈ D → (b : G) ∈ D → z' (a * b) = z' a + ρQ a (z' b) :=
      fun a b ha hb => hz ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨m, hm⟩ := hQ (x := z') ⟨⟨O, fun a u ha hu h => by
      rw [hz' a u ha hu, show z' u = 0 from h0 ⟨u, hu⟩ (hO h), map_zero, add_zero]⟩, hz'⟩
    exact ⟨m, fun g => hm g g.2⟩) U (fun g hg => (Z.normalCore_le hg).1) y hy fun g hg => (Z.normalCore_le hg).2
  exact ⟨m, fun g hg => hm ⟨g, hg.1⟩ hg.2⟩

end ArtinSoluble.R.Local
