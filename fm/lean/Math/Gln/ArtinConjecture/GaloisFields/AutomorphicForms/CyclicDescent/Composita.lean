import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SubsumDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p n : ℕ} [Fact p.Prime] {ι : DworkFamily.St.Ql p ≃+* ℂ} {r : DworkFamily.St.Rep p n} {e : ℕ}

theorem totallyComplex_mono {F E : Fld} (h : F ≤ E) (hF : IsTotallyComplexField F) : IsTotallyComplexField E := fun c hc => by
  obtain ⟨x, hx, hcx⟩ := hF c hc
  exact ⟨x, h hx, hcx⟩

theorem le_of_gal {F E : Fld} (h : Gal F ≤ Gal E) : E ≤ F := fun x hx => by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  exact fun g hg => mem_Gal.1 (h hg) x hx

theorem nf_sup (F E : Fld) [NumberField F] [NumberField E] : NumberField (F ⊔ E : Fld) :=
  { to_finiteDimensional := IntermediateField.finiteDimensional_sup F E }

theorem gal_sup (F E : Fld) : Gal (F ⊔ E) = Gal F ⊓ Gal E := IntermediateField.fixingSubgroup_sup

theorem sup_step {F E F' : Fld} [NumberField F] [NumberField E] [NumberField F'] (he : e.Prime)
    (hc : CycExt e F E) (h : F ≤ F') (hn : ¬ Gal F' ≤ Gal E) : CycExt e F' (E ⊔ F') := by
  haveI := nf_sup E F'
  obtain ⟨g0, hg0, hg0E⟩ := SetLike.not_le_iff_exists.1 hn
  obtain ⟨χ, hχ, hp⟩ := exists_char he hc
  refine ⟨le_sup_right, inferInstance, ?_, fun g hg x hx => ?_, g0, hg0, fun g hg => ?_⟩
  · have hN : ((Gal E).subgroupOf (Gal F)).Normal := ⟨fun a ha b => gal_conj hc b.2 ha⟩
    have hd : ((Gal E).subgroupOf (Gal F)).relIndex ((Gal F').subgroupOf (Gal F)) ∣ e := by
      have := Subgroup.relIndex_dvd_index_of_normal ((Gal E).subgroupOf (Gal F)) ((Gal F').subgroupOf (Gal F))
      rwa [show ((Gal E).subgroupOf (Gal F)).index = e from relIndex_cyc hc] at this
    rw [Subgroup.relIndex_subgroupOf (Gal_anti h)] at hd
    have h1 : (Gal E).relIndex (Gal F') = e := ((Nat.dvd_prime he).1 hd).resolve_left fun x =>
      hn (Subgroup.relIndex_eq_one.1 x)
    have h3 : F'.relfinrank (E ⊔ F') = (Gal (E ⊔ F')).relIndex (Gal F') := TotallyRealFunctoriality.QuadraticStepLifting.rf le_sup_right
    rw [gal_sup, Subgroup.inf_relIndex_right, h1] at h3
    have h4 := IntermediateField.finrank_bot_mul_relfinrank (F := ℚ) (A := F') (B := E ⊔ F') le_sup_right
    rw [h3] at h4
    rw [← h4, mul_comm]
  · have : (E ⊔ F').map (g : Qb ≃ₐ[ℚ] Qb).toAlgHom ≤ E ⊔ F' := by
      rw [IntermediateField.map_sup]
      refine sup_le_sup (fun y hy => ?_) (fun y hy => ?_)
      · obtain ⟨z, hz, rfl⟩ := hy
        exact hc.2.2.2.1 g (Gal_anti h hg) z hz
      · obtain ⟨z, hz, rfl⟩ := hy
        show g z ∈ F'
        rw [mem_Gal.1 hg z hz]
        exact hz
    exact this ⟨x, hx, rfl⟩
  · let a : Gal F := ⟨g0, Gal_anti h hg0⟩
    let b : Gal F := ⟨g, Gal_anti h hg⟩
    have ha : IsPrimitiveRoot ((χ a : Circle) : ℂ) e := IsPrimitiveRoot.iff_orderOf.2 (by
      haveI := Fact.mk he
      refine orderOf_eq_prime (by rw [← Circle.coe_pow, hp, Circle.coe_one]) fun x => hg0E ?_
      rw [← Circle.coe_one, Circle.coe_inj] at x
      exact (hχ a).1 x)
    haveI : NeZero e := ⟨he.ne_zero⟩
    obtain ⟨k, -, hk⟩ := ha.eq_pow_of_pow_eq_one (ξ := ((χ b : Circle) : ℂ))
      (by rw [← Circle.coe_pow, hp, Circle.coe_one])
    rw [← Circle.coe_pow, Circle.coe_inj, ← map_pow] at hk
    refine ⟨k, fun x hx => ?_⟩
    have m1 : (g0 ^ k)⁻¹ * g ∈ Gal E := (hχ ((a ^ k)⁻¹ * b)).1 (by rw [map_mul, map_inv, hk, inv_mul_cancel])
    have m2 : (g0 ^ k)⁻¹ * g ∈ Gal F' := (Gal F').mul_mem ((Gal F').inv_mem ((Gal F').pow_mem hg0 k)) hg
    have m3 : (g0 ^ k)⁻¹ * g ∈ Gal (E ⊔ F') := by rw [gal_sup]; exact ⟨m1, m2⟩
    calc g x = (g0 ^ k * ((g0 ^ k)⁻¹ * g)) x := by rw [mul_inv_cancel_left]
      _ = (g0 ^ k) (((g0 ^ k)⁻¹ * g) x) := rfl
      _ = (g0 ^ k) x := by rw [mem_Gal.1 m3 x hx]

def Mch (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (K : Fld) (T : Finset ℕ) : Prop :=
  ∃ _ : NumberField K, ∃ (M : Multiset (Cl K)) (B : Finset ℕ),
    (∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → FormalSumMatchesAt ι r K M Q) ∧
    ∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → FormalSumMatchesAt ι r K M Q

theorem Mt_baseChange {F E : Fld} [NumberField F] [NumberField E] (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime)
    (hc : CycExt e F E) (hr : DworkFamily.St.IsRep F r) {M : Multiset (Cl F)} {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (u : IsUnramifiedExtensionAt F E Q) (h : FormalSumMatchesAt ι r F M Q) : FormalSumMatchesAt ι r E (bc hbc hF he hc M) Q := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  obtain ⟨hgd, hP⟩ := baseChange_param hbc hF he hc M (pl E Q hQ) (by rw [under_place₂ hc.1 hQ]; exact (h.2 hQ).1)
  obtain ⟨-, hE⟩ := frob_up he hc (pow_gal he hc) hQ u hg
  refine formalSumMatchesAt_of_param_eq (rep_mono hc.1 hr) hQ (fun x hx => h.1 x ⟨hx.1, Gal_anti hc.1 hx.2⟩) hgd hE (hP.trans ?_)
  rw [under_place₂ hc.1 hQ, (places_over_place he hc (pow_gal he hc) hQ u hg _ (under_place₂ hc.1 hQ)).2.1, (h.2 hQ).2 g hg,
    frobeniusParameters_pow hr hg.1]

theorem over_off {B : Finset ℕ} {Q : Ideal Zb} (hQ : Q.IsMaximal) {l : ℕ} (hl : l.Prime) (hlQ : (l : Zb) ∈ Q)
    (hlB : l ∉ B) : Off B Q := fun q hq hqp hqQ => by
  have hco : Nat.Coprime l q := (Nat.coprime_primes hl hqp).2 fun x => hlB (x ▸ hq)
  obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hco
  have : ((a * l + b * q : ℤ) : Zb) ∈ Q := by
    push_cast
    exact Q.add_mem (Q.mul_mem_left _ hlQ) (Q.mul_mem_left _ hqQ)
  rw [hab, Int.cast_one] at this
  exact hQ.ne_top ((Q.eq_top_iff_one).2 this)

theorem matching_extension {F E : Fld} [NumberField E] (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime) (hc : CycExt e F E)
    (hr : DworkFamily.St.IsRep F r) {T : Finset ℕ} (hT : ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ T, (l : Zb) ∈ Q) → IsUnramifiedExtensionAt F E Q)
    (h : Mch ι r F T) : Mch ι r E T := by
  obtain ⟨hNF, M, B, h1, h2⟩ := h
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  exact ⟨inferInstance, bc hbc hF he hc M, B ∪ B',
    fun Q hQ hl => Mt_baseChange hbc hF he hc hr hQ (hT Q hQ hl) (h1 Q hQ hl),
    fun Q hQ o => Mt_baseChange hbc hF he hc hr hQ (hB' Q hQ (off_r o)) (h2 Q hQ (off_l o))⟩

def Inv (ι : DworkFamily.St.Ql p ≃+* ℂ) (r : DworkFamily.St.Rep p n) (L1 : Fld) (e1 : ℕ) (F : Fld) [NumberField F]
    (M : Multiset (Cl F)) : Prop :=
  ∃ B : Finset ℕ, ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
    ∀ g, IsFrob F Q g → P M (pl F Q hQ) = multisetPairwiseMul (FrobeniusParameters ι r g) (CyclicCharacterFrobeniusParams L1 e1 g)

theorem eventually_param_mem_frobeniusParameters {L1 : Fld} {e1 : ℕ} {F : Fld} [NumberField F] {M : Multiset (Cl F)} (h : Inv ι r L1 e1 F M) :
    ∃ B : Finset ℕ, ∀ Q (hQ : Q.IsMaximal), Off B Q → GoodM M (pl F Q hQ) ∧
      ∀ g, IsFrob F Q g → g ∈ Gal L1 → ∀ x ∈ P M (pl F Q hQ), x ∈ FrobeniusParameters ι r g := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun Q hQ o => ⟨(hB Q hQ o).1, fun g hg hgL x hx => ?_⟩⟩
  rw [(hB Q hQ o).2 g hg, CyclicCharacterFrobeniusParams, if_pos hgL, multisetPairwiseMul_replicate_one] at hx
  exact Multiset.mem_of_mem_nsmul hx

theorem wt_pow {L0 L1 : Fld} [NumberField L0] [NumberField L1] {e1 : ℕ} (he : e1.Prime) (hc : CycExt e1 L0 L1)
    {g : G} (hg : g ∈ Gal L0) (f : ℕ) : (CyclicCharacterFrobeniusParams L1 e1 g).map (· ^ f) = CyclicCharacterFrobeniusParams L1 e1 (g ^ f) := by
  obtain ⟨χ, hχ, hp⟩ := exists_char he hc
  have h : ∀ x : Gal L0, ((χ x : Circle) : ℂ) ^ e1 = 1 ∧ (((χ x : Circle) : ℂ) = 1 ↔ (x : G) ∈ Gal L1) :=
    fun x => ⟨by rw [← Circle.coe_pow, hp, Circle.coe_one], by rw [← Circle.coe_one, Circle.coe_inj]; exact hχ x⟩
  have h2 : ((χ ((⟨g, hg⟩ : Gal L0) ^ f) : Circle) : ℂ) = ((χ ⟨g, hg⟩ : Circle) : ℂ) ^ f := by
    rw [map_pow, Circle.coe_pow]
  rw [← wt_range he (h ⟨g, hg⟩).1 (h ⟨g, hg⟩).2]
  refine Eq.trans ?_ (wt_range (g := g ^ f) he (h (⟨g, hg⟩ ^ f)).1 (h (⟨g, hg⟩ ^ f)).2)
  rw [Multiset.map_map, h2]
  exact Multiset.map_congr rfl fun k _ => by simp [← pow_mul, mul_comm]

theorem multisetPairwiseMul_map_pow (X W : Multiset ℂ) (f : ℕ) : (multisetPairwiseMul X W).map (· ^ f) = multisetPairwiseMul (X.map (· ^ f)) (W.map (· ^ f)) := by
  rw [multisetPairwiseMul, multisetPairwiseMul, Multiset.map_bind, Multiset.bind_map]
  exact Multiset.bind_congr fun x _ => by simp [Multiset.map_map, mul_pow]

theorem invariant_baseChange₂ {F E L0 L1 : Fld} [NumberField F] [NumberField E] [NumberField L0] [NumberField L1] {e1 : ℕ}
    (he1 : e1.Prime) (hc1 : CycExt e1 L0 L1) (h0 : L0 ≤ F) (hbc : ArtinGalois.BEnd.InCycBC) (hF : IsTotallyComplexField F) (he : e.Prime)
    (hc : CycExt e F E) (hr : DworkFamily.St.IsRep F r) {S0 : Finset ℕ}
    (hu : ∀ Q : Ideal Zb, Q.IsMaximal → Off S0 Q → RegularReciprocity.St.UnrAt F Q r)
    {M : Multiset (Cl F)} (h : Inv ι r L1 e1 F M) : Inv ι r L1 e1 E (bc hbc hF he hc M) := by
  letI := ArtinGalois.alg hc.1
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := exists_finset_unramified_off F E
  obtain ⟨B'', hB''⟩ := exists_finset_unramified_off F L1
  refine ⟨B ∪ (B' ∪ (B'' ∪ S0)), fun Q hQ o => ?_⟩
  have u := hB' Q hQ (off_l (off_r o))
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob F Q
  obtain ⟨hgd, hP⟩ := baseChange_param hbc hF he hc M (pl E Q hQ) (by rw [under_place₂ hc.1 hQ]; exact (hB Q hQ (off_l o)).1)
  refine ⟨hgd, fun g' hg' => hP.trans ?_⟩
  obtain ⟨-, hE⟩ := frob_up he hc (pow_gal he hc) hQ u hg
  rw [under_place₂ hc.1 hQ, (places_over_place he hc (pow_gal he hc) hQ u hg _ (under_place₂ hc.1 hQ)).2.1,
    (hB Q hQ (off_l o)).2 g hg, multisetPairwiseMul_map_pow, ← frobeniusParameters_pow hr hg.1, wt_pow he1 hc1 (Gal_anti h0 hg.1)]
  haveI := hQ
  have huE : RegularReciprocity.St.UnrAt E Q r := fun x hx => hu Q hQ (off_r (off_r (off_r o))) x ⟨hx.1, Gal_anti hc.1 hx.2⟩
  rw [frobeniusParameters_eq_of_isFrob (rep_mono hc.1 hr) huE hE hg']
  congr 1
  have hi : (g ^ dg E e g)⁻¹ * g' ∈ Gal L1 := hB'' Q hQ (off_l (off_r (off_r o)))
    ⟨ClassFieldsTheory.A.frob_eq hE hg', Gal_anti hc.1 ((Gal E).mul_mem ((Gal E).inv_mem hE.1) hg'.1)⟩
  refine if_congr ⟨fun x => ?_, fun x => ?_⟩ rfl rfl
  · simpa using (Gal L1).mul_mem x hi
  · simpa using (Gal L1).mul_mem x ((Gal L1).inv_mem hi)

end ArtinGaloisProofs.b1_b91
