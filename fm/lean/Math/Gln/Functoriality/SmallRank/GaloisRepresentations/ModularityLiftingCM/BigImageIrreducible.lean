import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LargeSplitPrimes
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
noncomputable section
namespace ModularityOverCMFields
namespace BigImageIrreducibility
variable {l : ℕ} [Fact l.Prime]

theorem residueEmbedding_one : zk l 1 = 1 := by simp [zk, ZMod.val_one]

theorem residueEmbedding_zero : zk l 0 = 0 := by simp [zk]

theorem top_of {W : Submodule (kl l) (Fin 2 → kl l)}
    (hW : ∀ s : Matrix (Fin 2) (Fin 2) (ZMod l), s.det = 1 → ∀ z ∈ W, s.map (zk l) *ᵥ z ∈ W)
    {y : Fin 2 → kl l} (hy : y ∈ W) (y0 : y ≠ 0) : W = ⊤ := by
  have d1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod l)).det = 1 := by simp [Matrix.det_fin_two]
  have d2 : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (ZMod l)).det = 1 := by simp [Matrix.det_fin_two]
  have D1 : ∀ z ∈ W, ![z 1, 0] ∈ W := fun z hz => by
    have := W.sub_mem (hW _ d1 z hz) hz
    convert this using 1
    ext i; fin_cases i <;> simp [residueEmbedding_one, residueEmbedding_zero]
  have D2 : ∀ z ∈ W, ![0, z 0] ∈ W := fun z hz => by
    have := W.sub_mem (hW _ d2 z hz) hz
    convert this using 1
    ext i; fin_cases i <;> simp [residueEmbedding_one, residueEmbedding_zero]
  have sc : ∀ (c : kl l) (z : Fin 2 → kl l), c ≠ 0 → c • z ∈ W → z ∈ W := fun c z hc h => by
    simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ h
  have e01 : ![(1 : kl l), 0] ∈ W ∧ ![(0 : kl l), 1] ∈ W := by
    by_cases h1 : y 1 = 0
    · have h0 : y 0 ≠ 0 := fun h0 => y0 (by ext i; fin_cases i <;> simp [h0, h1])
      have b : ![(0 : kl l), 1] ∈ W := sc (y 0) _ h0 (by convert D2 y hy using 1; ext i; fin_cases i <;> simp)
      exact ⟨by simpa using D1 _ b, b⟩
    · have a : ![(1 : kl l), 0] ∈ W := sc (y 1) _ h1 (by convert D1 y hy using 1; ext i; fin_cases i <;> simp)
      exact ⟨a, by simpa using D2 _ a⟩
  refine eq_top_iff.2 fun z _ => ?_
  have e : z = z 0 • ![(1 : kl l), 0] + z 1 • ![(0 : kl l), 1] := by ext i; fin_cases i <;> simp
  rw [e]
  exact W.add_mem (W.smul_mem _ e01.1) (W.smul_mem _ e01.2)

theorem irreducible_of_big_image {F : Fld} {ρb : Rep 2 (kl l)} (h : ImA F ρb) : Irr (Gal F) ρb := by
  obtain ⟨X, -, h2⟩ := h
  intro V hV
  set W := V.comap (Matrix.mulVecLin (X⁻¹ : GL (Fin 2) (kl l)).val) with hWd
  have hW : ∀ s : Matrix (Fin 2) (Fin 2) (ZMod l), s.det = 1 → ∀ z ∈ W, s.map (zk l) *ᵥ z ∈ W := by
    intro s hs z hz
    obtain ⟨g, hg, e⟩ := h2 s hs
    have e2 : (X⁻¹ : GL (Fin 2) (kl l)).val * s.map (zk l) = (ρb g).val * (X⁻¹ : GL (Fin 2) (kl l)).val := by
      rw [← e, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul]
    show (X⁻¹ : GL (Fin 2) (kl l)).val *ᵥ (s.map (zk l) *ᵥ z) ∈ V
    rw [Matrix.mulVec_mulVec, e2, ← Matrix.mulVec_mulVec]
    exact hV g hg.1 _ hz
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have mem : ∀ v, v ∈ V ↔ X.val *ᵥ v ∈ W := fun v => by
    show _ ↔ (X⁻¹ : GL (Fin 2) (kl l)).val *ᵥ (X.val *ᵥ v) ∈ V
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hy0 : X.val *ᵥ v ≠ 0 := fun e => v0 (by
    have : (X⁻¹ : GL (Fin 2) (kl l)).val *ᵥ (X.val *ᵥ v) = (X⁻¹ : GL (Fin 2) (kl l)).val *ᵥ 0 := by rw [e]
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this)
  have Wt := top_of hW ((mem v).1 hv) hy0
  exact eq_top_iff.2 fun z _ => (mem z).2 (Wt ▸ Submodule.mem_top)

theorem exPrime {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : ((p : ℤ)) ∈ P.under ℤ := by rw [e]; exact Ideal.mem_span_singleton_self _
  simpa [Ideal.under, Ideal.mem_comap] using this

theorem prime_eq {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : p = q := by
  by_contra h
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 h)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e2 ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

theorem off_of {T₀ T₁ : Finset ℕ} (h : ∀ p ∈ T₁, p ∉ T₀) {P : Ideal Zb} (hP : P.IsMaximal) (n : ¬ Off T₁ P) :
    Off T₀ P := by
  intro p hp pp hpP
  simp only [Off, not_forall, not_not] at n
  obtain ⟨p', h', pp', hm⟩ := n
  exact h p' h' (by rw [prime_eq hP pp' pp hm hpP]; exact hp)

theorem off_one {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (pp : p.Prime) (hp : (p : Zb) ∈ P)
    (h : p ∉ B) : Off B P :=
  fun p' h' pp' m => h (by rw [prime_eq hP pp pp' hp m]; exact h')

theorem off_mono {B B' : Finset ℕ} (h : B' ⊆ B) {P : Ideal Zb} (o : Off B P) : Off B' P := fun p hp => o p (h hp)

theorem off_erase {B : Finset ℕ} {l : ℕ} {P : Ideal Zb} (o : Off (B.erase l) P) (hl : (l : Zb) ∉ P) : Off B P :=
  fun p hp pp => if e : p = l then by rw [e]; exact hl else o p (Finset.mem_erase.2 ⟨e, hp⟩) pp

theorem go_sup {A B : Fld} (a : GalOver ⊥ A) (b : GalOver ⊥ B) : GalOver ⊥ (A ⊔ B) :=
  ⟨bot_le, fun g hg h hh => by rw [Gal_sup] at hh ⊢; exact ⟨a.2 g hg h hh.1, b.2 g hg h hh.2⟩⟩

theorem exists_galois_field_reduction_trivial {k : Fld} [NumberField k] {R : Rep 2 (Ol l)} (hR : IsRep (Gal k) R) :
    ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ ∀ g ∈ Gal X, red R g = 1 := by
  obtain ⟨N, hN, hNk⟩ := exists_ker' (inferInstance : FiniteDimensional ℚ k) hR
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' hN
  exact ⟨X, fX, ⟨bot_le, fun g _ h hh => nml g h hh⟩, fun g hg => ((hNk g).1 (Gal_anti le hg)).2⟩

theorem isMaximal_galois_smul₃ (u : G) {Q : Ideal Zb} (hQ : Q.IsMaximal) : (u • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

theorem natCast_mem_galois_smul {k : Fld} {g : G} (hg : g ∈ Gal k) {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∈ P) : (n : Zb) ∈ g • P := by
  by_contra h'
  have := TotallyRealModularity.ModularityQuadraticParameters.nat_smul (inv_mem hg) h'
  rw [inv_smul_smul] at this
  exact this h

end BigImageIrreducibility
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt hs)
noncomputable section
namespace ModularityOverCMFields
namespace BigImageIrreducibility
variable {l : ℕ} [Fact l.Prime]

theorem residueCard_eq_of_local_le {k F : Fld} [NumberField k] [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) (hkF : k ≤ F)
    (hloc : loc k P ≤ Gal F) : GaloisComparison.qq F P = GaloisComparison.qq k P :=
  PolarisedDeformation.ke.residueCard_eq_of_decomposition_eq inferInstance inferInstance hP
    (le_antisymm (inf_le_inf_left _ (Gal_anti hkF)) fun g hg => ⟨hg.1, hloc hg⟩)

theorem frob_down {k F : Fld} [NumberField k] [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) (hkF : k ≤ F)
    (hloc : loc k P ≤ Gal F) {φ : G} (h : IsFrob F P φ) : IsFrob k P φ := by
  refine ⟨Gal_anti hkF h.1, fun x => ?_⟩
  have := h.2 x
  rwa [show Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) from residueCard_eq_of_local_le hP hkF hloc] at this

theorem matches_of_frobenius_hecke_poly {k F : Fld} [NumberField k] [NumberField F] {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)}
    {s : TotallyRealModularity.Pl k → Multiset ℂ} {π : Cusp F (Fin 2)} {P : Ideal Zb} (hP : P.IsMaximal) (hkF : k ≤ F)
    (hloc : loc k P ≤ Gal F) (hS : Sph π P) (hF : UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP))
    (hk : UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (s (pl k P hP)))) : SphericalWithParameterAt k s π P hP := by
  refine ⟨hS, ?_⟩
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have hq := residueCard_eq_of_local_le hP hkF hloc
  have hK : IsFrob F P φ := ⟨hloc ⟨frob_Dec hφ, hφ.1⟩, fun x => by
    have := hφ.2 x
    rw [show Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) from hq]
    exact this⟩
  have h1 := hF.2 φ hK
  rw [hk.2 φ hφ] at h1
  have h2 : hp2 π P hP = hs (GaloisComparison.qq k P) (AutomorphicTensorProduct.sat (π.loc (pt F P hP).v)) := by rw [← hq]; rfl
  rw [h2] at h1
  exact (TotallyRealModularity.ModularityQuadraticParameters.hs_inj (TotallyRealModularity.ModularityQuadraticParameters.residueNorm_pos P hP) h1).symm

end BigImageIrreducibility
open BigImageIrreducibility in
theorem L.potentialModularityOfLiftImplication_holds : L.PotentialModularityOfLiftImplication := by
  rintro ⟨C, hL⟩ hT hQU hFl hTg hBc hLA
  refine ⟨C, fun l _ k _ _ ι R q π' T₀ s hC hsl hR hF hlT hqT hg Z hZ => ?_⟩
  obtain ⟨P₀, m₀, o₀, pure⟩ := hR.pure T₀
  obtain ⟨p₀, pp₀, hp₀⟩ := exPrime m₀
  have hz : ∀ P ∈ Z, P.IsMaximal ∧ Off T₀ P := fun P m => let ⟨hP, h⟩ := hZ P m; ⟨hP, h P hP rfl⟩
  choose! pz hpz using fun P (m : P ∈ Z) => exPrime (hz P m).1
  set T₁ := insert p₀ (Z.image pz) with hT₁
  have T₁T₀ : ∀ p ∈ T₁, p ∉ T₀ := by
    intro p hp
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact fun h' => o₀ p₀ h' pp₀ hp₀
    · obtain ⟨P, m, rfl⟩ := Finset.mem_image.1 h
      exact fun h' => (hz P m).2 _ h' (hpz P m).1 (hpz P m).2
  have hkp : kp k ≤ k := inf_le_left
  have fkp : FiniteDimensional ℚ (kp k) :=
    Module.Finite.of_injective (IntermediateField.inclusion hkp).toLinearMap (IntermediateField.inclusion hkp).injective
  obtain ⟨Z₁, z1, -, z3⟩ := AutomorphyLiftingStatement.reps fkp (fun P => P.IsMaximal ∧ ¬ Off T₁ P) T₁ (fun P h => h)
  obtain ⟨X, fX, gX, redX⟩ := exists_galois_field_reduction_trivial hR.rep
  have hY : ∀ g ∈ Gal (X ⊔ cyc l), red R g = 1 ∧ g ∈ Gal (cyc l) := fun g h => by
    rw [Gal_sup] at h; exact ⟨redX g h.1, h.2⟩
  obtain ⟨NQ, fNQ, gNQ, hNQ⟩ := hQU l k R (T₀.erase l) inferInstance hR.rep (by simp)
  obtain ⟨-, NA, fNA, gNA, kNA⟩ := hLA k π' hF.1.2.2
  obtain ⟨n, hn1, hn⟩ := Nat.exists_infinite_primes (T₀.sup id + l + 51)
  have nS : n ∉ T₀.erase l := fun h => by
    have h2 : id n ≤ T₀.sup id := Finset.le_sup (Finset.mem_of_mem_erase h)
    simp only [id] at h2
    omega
  obtain ⟨F, S', hkF, ⟨nF, cmF⟩, bF, lF, qF, SS', lS', qS', lvF, hU, dF, hZF⟩ :=
    hFl C l k (T₀.erase l) Z₁ X (NQ ⊔ NA) (X ⊔ cyc l) q n fX gX (AutomorphyLiftingStatement.fd_sup fNQ fNA) (go_sup gNQ gNA)
      (AutomorphyLiftingStatement.fd_sup fX (fd_cyc (Nat.Prime.pos Fact.out))) (go_sup gX (PolarisedDeformation.mm1.galOver_cyc l)) hC hsl hR.gq.1
      hR.gq.2.2.1 hn (by omega) (by omega) (by simp) nS (fun h => hqT (Finset.mem_of_mem_erase h))
      (fun P m => have o := off_of T₁T₀ (z1 P m).1 (z1 P m).2
        ⟨(z1 P m).1, off_mono (Finset.erase_subset l T₀) o, o l hlT Fact.out⟩)
  have zP : ∀ P, P.IsMaximal → ¬ Off T₁ P → Off S' P ∧ loc k P ≤ Gal F ∧ Spl F P := by
    intro P hP no
    obtain ⟨P', m', g, hgk, e⟩ := z3 P ⟨hP, no⟩
    obtain ⟨o', hz'⟩ := hZF P' m'
    obtain ⟨hl', hs'⟩ := hz' g hgk
    subst e
    exact ⟨fun p hp pp => TotallyRealModularity.ModularityQuadraticParameters.nat_smul hgk (o' p hp pp), hl', hs'⟩
  have goodS : ∀ P (hP : P.IsMaximal), Off S' P → (l : Zb) ∉ P → Off T₀ P :=
    fun P _ o hl => off_erase (off_mono SS' o) hl
  have tg := hTg l k F X (X ⊔ cyc l) (NQ ⊔ NA) ι R q S' hkF inferInstance hR lS'
    (fun P hP o hl => (hg P hP (goodS P hP o hl)).1) redX hY dF lF.2 qF
    (fun P hP _ hl g hgm => by
      rw [Gal_sup] at hgm
      by_cases o : Off (T₀.erase l) P
      · rw [(hg P hP (off_erase o hl)).1 g hgm.1]; simp
      · exact hNQ P hP o hl g ⟨hgm.1, hgm.2.1⟩) hU
  have irr : Irr (Gal F) (red R) := irreducible_of_big_image (LiftingHypothesesRestriction.img_of hkF hR.rep.1 hR.img hY dF)
  obtain ⟨π₂, B, hB, lev₂, cg₂⟩ := hBc l k F (NQ ⊔ NA) ι R π' S' T₁ hkF hF
    (fun P hP τ hτ hN => kNA P hP τ hτ (by rw [Gal_sup] at hN; exact hN.2)) hR.rep irr
    (fun P hP o => by
      by_cases hl : (l : Zb) ∈ P
      · exact hF.2.1 P hP hl
      · exact (hg P hP (goodS P hP o hl)).2.1) (fun P hP no => (hU P hP no).2)
    (fun P hP no => ⟨(zP P hP no).1, (zP P hP no).2.1, (hg P hP (off_of T₁T₀ hP no)).2.2.2⟩)
  have n₀ : ¬ Off T₁ P₀ := fun o => o p₀ (Finset.mem_insert_self _ _) pp₀ hp₀
  obtain ⟨π, lev, fr⟩ := hL l F ι B _ π₂ R bF lF lvF tg lev₂ cg₂ (hT F π₂ lev₂.1)
    ⟨P₀, m₀, ⟨off_one m₀ pp₀ hp₀ fun h => hB p₀ h (Finset.mem_insert_self _ _), fun h => h.2 (zP P₀ m₀ n₀).1,
      o₀ l hlT Fact.out, (zP P₀ m₀ n₀).2.2⟩, fun φ hφ => by
        obtain ⟨t, e, b⟩ := pure φ (frob_down m₀ hkF (zP P₀ m₀ n₀).2.1 hφ)
        exact ⟨t, e, by rw [residueCard_eq_of_local_le m₀ hkF (zP P₀ m₀ n₀).2.1]; exact b⟩⟩
  have key : ∀ P hP, Off B P → Off T₀ P → Off S' P → Spl F P → loc k P ≤ Gal F → SphericalWithParameterAt k s π P hP :=
    fun P hP oB oT oS sp hloc => matches_of_frobenius_hecke_poly hP hkF hloc (lev.2.1 P hP fun h => h.2 oS)
      (fr P hP ⟨oB, fun h => h.2 oS, oT l hlT Fact.out, sp⟩) (hg P hP oT).2.2.1
  refine ⟨F, nF, cmF, π, B ∪ T₀ ∪ S', hkF, lev.1, fun P hP o hD => ?_, fun P m g hgk => ?_⟩
  · obtain ⟨o1, o3⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o1
    exact key P hP o1 o2 o3 (fun x hx => hD hx.1) (inf_le_left.trans hD)
  · have hm := isMaximal_galois_smul₃ g (hz P m).1
    have mT : pz P ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)
    have no : ¬ Off T₁ (g • P) := fun o => o (pz P) mT (hpz P m).1 (natCast_mem_galois_smul hgk (hpz P m).2)
    obtain ⟨oS, hloc, sp⟩ := zP _ hm no
    exact ⟨hloc, fun hP => key _ hP (off_one hm (hpz P m).1 (natCast_mem_galois_smul hgk (hpz P m).2) fun h => hB _ h mT)
      (off_of T₁T₀ hm no) oS sp hloc⟩
end ModularityOverCMFields
end
end
