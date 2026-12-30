import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem dvd_one_add_sq_pow_sub_one (a : ℕ) : (p : ℤ) ∣ (((1 + p ^ 2) ^ a : ℕ) : ℤ) - 1 := by
  have h1 : (1 : ℤ) ≡ 1 + (p : ℤ) ^ 2 [ZMOD p] := by
    rw [Int.modEq_iff_dvd]; exact ⟨p, by ring⟩
  have := (h1.pow a).dvd
  push_cast
  simpa using this

theorem pow_pow_card_eq_self_of_dvd_sub_one {Q : Type} [Group Q] {m : ℕ} (hQ : Nat.card Q = p ^ m) (z : Q) (A : ℕ)
    (hA : (p : ℤ) ∣ (A : ℤ) - 1) : z ^ (A ^ p ^ m) = z := by
  have hp := (Fact.out : p.Prime)
  have h2 : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((A ^ p ^ m : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by
    have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := (A : ℤ)) (b := 1) (by simpa using hA) m
    push_cast
    simpa using this
  have h3 : A ^ p ^ m % p ^ (m + 1) = 1 % p ^ (m + 1) := (Nat.modEq_iff_dvd.2 h2).symm
  have h4 : 1 % p ^ (m + 1) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero m) hp.one_lt)
  have hz : z ^ p ^ (m + 1) = 1 := by rw [pow_succ, pow_mul, ← hQ, pow_card_eq_one', one_pow]
  conv_lhs => rw [← Nat.mod_add_div (A ^ p ^ m) (p ^ (m + 1))]
  rw [pow_add, pow_mul, hz, one_pow, mul_one, h3, h4, pow_one]

def monoidHomIterate₂ {F : Type} [Group F] (f : F →* F) : ℕ → (F →* F)
  | 0 => MonoidHom.id F
  | n + 1 => f.comp (monoidHomIterate₂ f n)

theorem monoidHom_iterate_apply {F : Type} [Group F] (f : F →* F) (n : ℕ) (g : F) :
    monoidHomIterate₂ f n g = (⇑f)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem continuous_monoidHom_iterate {F : Type} [Group F] [TopologicalSpace F] (f : F →* F) (hf : Continuous f)
    (n : ℕ) : Continuous (monoidHomIterate₂ f n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact hf.comp ih

theorem monoidHom_iterate_eq_pow_pow {F : Type} [Group F] (f : F →* F) (z : F) (A : ℕ) (hz : f z = z ^ A) (n : ℕ) :
    monoidHomIterate₂ f n z = z ^ (A ^ n) := by
  induction n with
  | zero => simp [monoidHomIterate₂]
  | succ n ih =>
    show f (monoidHomIterate₂ f n z) = _
    rw [ih, map_pow, hz, ← pow_mul, pow_succ']

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_iterate_pow_trivial_mod_open_normal (hF : ProP p F) (x : Fin 2 → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ 2 x)
    (f : F →* F) (hf : Continuous f) (A B : ℕ) (hA : (p : ℤ) ∣ (A : ℤ) - 1)
    (hB : (p : ℤ) ∣ (B : ℤ) - 1) (h0 : f (x 0) = (x 0 : F) ^ A) (h1 : f (x 1) = (x 1 : F) ^ B)
    (N : Subgroup F) [N.Normal] (hN : IsOpen (N : Set F)) :
    ∃ m : ℕ, ∀ g : F, (((⇑f)^[p ^ m] g : F) : F ⧸ N) = (g : F ⧸ N) := by
  obtain ⟨m, hm⟩ := hF N hN inferInstance
  have hm' : Nat.card (F ⧸ N) = p ^ m := hm
  obtain ⟨hfin, hpg⟩ := proP_quotient_finite_and_isPGroup p hF N hN
  refine ⟨m, fun g => ?_⟩
  have e0 : ((monoidHomIterate₂ f (p ^ m) (x 0 : F) : F) : F ⧸ N) = ((x 0 : F) : F ⧸ N) := by
    rw [monoidHom_iterate_eq_pow_pow f _ A h0, QuotientGroup.mk_pow, pow_pow_card_eq_self_of_dvd_sub_one p hm' _ A hA]
  have e1 : ((monoidHomIterate₂ f (p ^ m) (x 1 : F) : F) : F ⧸ N) = ((x 1 : F) : F ⧸ N) := by
    rw [monoidHom_iterate_eq_pow_pow f _ B h1, QuotientGroup.mk_pow, pow_pow_card_eq_self_of_dvd_sub_one p hm' _ B hB]
  have hu := (hx (F ⧸ N) hpg (fun k => ((x k : F) : F ⧸ N))).unique
    (y₁ := (QuotientGroup.mk' N).comp ((monoidHomIterate₂ f (p ^ m)).comp (⊤ : Subgroup F).subtype))
    (y₂ := (QuotientGroup.mk' N).comp ((MonoidHom.id F).comp (⊤ : Subgroup F).subtype))
    ⟨isLocallyConstant_mk_comp_of_continuous N hN _ (continuous_monoidHom_iterate f hf _), fun k => by
      fin_cases k
      · exact e0
      · exact e1⟩
    ⟨isLocallyConstant_mk_comp_of_continuous N hN _ continuous_id, fun k => rfl⟩
  have := DFunLike.congr_fun hu ⟨g, Subgroup.mem_top g⟩
  rw [← monoidHom_iterate_apply]
  exact this

theorem exists_prime_pow_eq_succ (m : ℕ) : ∃ k, p ^ m = k + 1 :=
  ⟨p ^ m - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩

theorem mulAut_pow_apply_eq_iterate₂ (φ : MulAut F) (n : ℕ) (g : F) : (φ ^ n) g = (⇑φ)^[n] g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [pow_succ, MulAut.mul_apply, ih, Function.iterate_succ_apply]

theorem exists_continuous_isGeneratorPowerAut (hF : ProP p F) (x : Fin 2 → (⊤ : Subgroup F)) (hx : FreeSys p ⊤ 2 x) (a b : ℕ) :
    ∃ φ : MulAut F, IsGeneratorPowerAut p φ x a b ∧ Continuous φ ∧ Pro p φ := by
  obtain ⟨ψ, hψc, hψx⟩ := exists_continuous_endomorphism_of_freeSystem p hF x hx ![(x 0 : F) ^ ((1 + p ^ 2) ^ a), (x 1 : F) ^ ((1 + p ^ 2) ^ b)]
  have h0 : ψ (x 0) = (x 0 : F) ^ ((1 + p ^ 2) ^ a) := by simpa using hψx 0
  have h1 : ψ (x 1) = (x 1 : F) ^ ((1 + p ^ 2) ^ b) := by simpa using hψx 1
  have htr : ∀ (N : Subgroup F) [N.Normal], IsOpen (N : Set F) →
      ∃ m : ℕ, ∀ g : F, (((⇑ψ)^[p ^ m] g : F) : F ⧸ N) = (g : F ⧸ N) :=
    fun N _ hN => exists_iterate_pow_trivial_mod_open_normal p hF x hx ψ hψc _ _ (dvd_one_add_sq_pow_sub_one p a) (dvd_one_add_sq_pow_sub_one p b) h0 h1 N hN
  have hinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_one ψ).2 fun g hg => eq_one_of_mem_all_open_normal₂ g fun N hN hNn => ?_
    obtain ⟨m, hm⟩ := htr N hN
    obtain ⟨k, hk⟩ := exists_prime_pow_eq_succ p m
    have h := hm g
    rw [hk, Function.iterate_succ_apply, hg, Function.iterate_fixed (map_one ψ)] at h
    have := QuotientGroup.eq.1 h
    simpa using this
  have hsurj : Function.Surjective ψ := by
    intro h
    have hcl : IsClosed (Set.range ψ) := (isCompact_range hψc).isClosed
    have hmem : h ∈ closure (Set.range ψ) := by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      have hV : {w : F | h * w ∈ U} ∈ 𝓝 (1 : F) :=
        (continuous_mul_left h).continuousAt.preimage_mem_nhds (by rw [mul_one]; exact hU)
      obtain ⟨N, hN, hNn, hNV⟩ := exists_open_normal_subset_of_mem_nhds _ hV
      obtain ⟨m, hm⟩ := htr N hN
      obtain ⟨k, hk⟩ := exists_prime_pow_eq_succ p m
      have h2 := hNV (QuotientGroup.eq.1 (hm h).symm)
      simp only [Set.mem_setOf_eq, mul_inv_cancel_left] at h2
      refine ⟨_, h2, ?_⟩
      rw [hk, Function.iterate_succ_apply']
      exact ⟨_, rfl⟩
    rw [hcl.closure_eq] at hmem
    exact hmem
  let φ : MulAut F := MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  refine ⟨φ, ⟨h0, h1⟩, hψc, fun N hN hNn => ?_⟩
  obtain ⟨m, hm⟩ := htr N hN
  refine ⟨m, fun g => ?_⟩
  rw [mulAut_pow_apply_eq_iterate₂]
  exact QuotientGroup.eq.1 (hm g).symm

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
