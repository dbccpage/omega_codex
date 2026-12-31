import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.EmbeddingExponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.HeckeCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N n u l : ℕ} [Fact l.Prime]

theorem exists_crystalline_char_extending_inertia (h25 : WeilDeligneTheory.CMCharacterExistence) {M : Fld} (hM : Fd M) {I : Type} [Finite I] (P : I → Ideal Zb)
    (ψ : I → G → (Ol l)ˣ) (e : ℕ)
    (hm : ∀ i, (P i).IsMaximal ∧ Spl M (P i)) (hd : ∀ i i', Same (kp M) (P i) (P i') → i = i')
    (hl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same (kp M) (P i) Q)
    (hψ : ∀ i, IsRep (loc M (P i)) (c1 (ψ i)) ∧ ((l : Zb) ∈ P i → PadicHodge.cris 1 l M (P i) (c1 (ψ i)))) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal M) (c1 θ) ∧ (∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      ∀ i, ∀ g ∈ Ine (P i) ⊓ Gal M, θ g = ψ i g := by
  obtain ⟨E₀, hE, le, -⟩ := hM.2.1
  have E := hs.sup_eq hM hE le
  have := WeilDeligneTheory.A.exists_crystalline_character_split h25 (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) hM.1.tr hE P ψ ((2 * e : ℕ) : ℤ)
    (by push_cast; exact even_two_mul _) (fun i => ⟨(hm i).1, fun g hg => Gal_anti le ((hm i).2 hg)⟩) hd hl
    (by rw [E]; exact hψ)
  rw [E] at this
  obtain ⟨θ, a, b, -, d⟩ := this
  refine ⟨θ, a, fun s hs sn g hg => ?_, d⟩
  have := b s hs (fun z => sn (by rw [← E, Gal_sup]; exact ⟨hs, z⟩)) g hg
  rwa [zpow_natCast] at this

theorem t_const (hN : N.Prime) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) {Q : Ideal Zb} (hQ : Dec Q ≤ Gal (cyc N))
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j Q) (hj' : PadicHodge.Ind j' Q) :
    tC N φ₀ (ι.toRingHom.comp j) = tC N φ₀ (ι.toRingHom.comp j') := by
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans l).conj Q j j' hj hj'
  have m : PadicHodge.res j γ ∈ Dec Q := by
    rw [← (PadicHodge.trans l).range Q j hj]
    exact ⟨γ, rfl⟩
  refine (embeddingExponent_eq_of_prime hN φ₀ _ fun z hz => ?_).symm
  have e : j' z = j z := by
    rw [hγ, ← PadicHodge.res_spec, mem_Gal_cyc.1 (hQ m) z hz]
  have := embeddingExponent_spec_of_prime hN φ₀ (ι.toRingHom.comp j) hz
  simpa [e] using this

theorem th_conj {L : Fld} (fL : Fd L) {θ : G → (Ol l)ˣ} {e : ℕ} (r : IsRep (Gal L) (c1 θ))
    (pl : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
      eps l g ^ e * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {g h : G} (hg : g ∈ Gal (kp L)) (hh : h ∈ Gal L) :
    (g ∈ Gal L → θ h = θ (g⁻¹ * h * g)) ∧
      (g ∉ Gal L → θ h = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ (-(e : ℤ)) * (θ (g⁻¹ * h * g))⁻¹) := by
  refine ⟨fun m => (WeilDeligneTheory.A.hom_conj (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 r).1 m hh).symm, fun m => ?_⟩
  have y : g⁻¹ * h * g ∈ Gal L := hf.inv_conj_mem_gal_of_fd fL hg hh
  have p := pl g hg m _ y
  rw [show g * (g⁻¹ * h * g) * g⁻¹ = h by group, GaloisComparison.eps_conj] at p
  have u : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ e * (θ (g⁻¹ * h * g) * θ h) = 1 := by
    apply WeilDeligneTheory.A.uq_injective
    apply Units.ext
    simpa [WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using p
  set a := θ (g⁻¹ * h * g)
  set b := θ h
  set c := WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ e with hc
  rw [zpow_neg, zpow_natCast]
  calc b = (c * a)⁻¹ * (c * (a * b)) := by group
    _ = c⁻¹ * a⁻¹ := by rw [u, mul_one, mul_inv]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N n u : ℕ}

def wW (N n u : ℕ) (σ : ZMod N) (φ₀ f : Qb →+* ℂ) : ℤ := ((n : ℤ) - 1) * mm N n u (σ * tC N φ₀ f)

theorem ex_prime {L : Fld} (fL : FiniteDimensional ℚ L) (hN : N.Prime) (C : ℕ) :
    ∃ p : ℕ, p.Prime ∧ C < p ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal L ∧ Dec P ≤ Gal (cyc N) := by
  have fc := fd_cyc hN.pos
  have fS : FiniteDimensional ℚ (L ⊔ ⊥ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fL inferInstance) fc
  have fX : FiniteDimensional ℚ (CyclotomicCompositumGaloisClosure L ⊥ N) := by
    unfold CyclotomicCompositumGaloisClosure
    infer_instance
  have gX : GalOver ⊥ (CyclotomicCompositumGaloisClosure L ⊥ N) := ⟨bot_le, fun g _ x hx => by
    unfold CyclotomicCompositumGaloisClosure at hx ⊢
    have : IsGalois ℚ (IntermediateField.normalClosure ℚ (L ⊔ ⊥ ⊔ cyc N : Fld) Qb) :=
      { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
        to_normal := normalClosure.normal ℚ _ Qb }
    exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem x hx g⟩
  have leX : (L ⊔ ⊥ ⊔ cyc N : Fld) ≤ CyclotomicCompositumGaloisClosure L ⊥ N := IntermediateField.le_normalClosure _
  obtain ⟨p, pp, Cp, h⟩ := Z.existsSplitPrime_holds _ C fX gX
  exact ⟨p, pp, Cp, fun P hP hp => ⟨(h P hP hp).trans (Gal_anti ((le_sup_left.trans le_sup_left).trans leX)),
    (h P hP hp).trans (Gal_anti (le_sup_right.trans leX))⟩⟩

section
variable {l : ℕ} [Fact l.Prime]

theorem w_conj (hp : Par N n u) (hN : N.Prime) (hom : Z.ConjActsByNeg) {L : Fld} (fL : Fd L) (hK : K0 N n u ≤ L)
    {σ : ZMod N} (hσ : σ ≠ 0) (φ₀ f : Qb →+* ℂ) {g : G} (hg : g ∈ Gal (kp L)) :
    (g ∈ Gal L → wW N n u σ φ₀ f = wW N n u σ φ₀ (f.comp (g : Qb →+* Qb))) ∧
      (g ∉ Gal L → wW N n u σ φ₀ f = ((n : ℤ) - 1) * ((N : ℤ) - n - 1) - wW N n u σ φ₀ (f.comp (g : Qb →+* Qb))) := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨a, ha⟩ := SolubleExtensionTower.exists_actsOnRootsOfUnityByPow_of_prime hN g
  have e := mul_embeddingExponent_comp_of_prime hN φ₀ f ha
  set t := tC N φ₀ (f.comp (g : Qb →+* Qb)) with ht
  have t0 : t ≠ 0 := tC_ne_zero hN _ _
  refine ⟨fun m => ?_, fun m => ?_⟩
  · have := SolubleExtensionTower.memPowersMod_of_mem_gal_K0 hp hN (Gal_anti hK m) ha
    simp only [wW]
    rw [← e, ← ht, show σ * (a * t) = σ * t * a by ring, mm_mul_of_memPowersMod hp _ this]
  · obtain ⟨a', h1, h2⟩ := hom L N n u fL hp hN hK g hg m
    have e1 : a = -a' := eq_of_actsOnRootsOfUnityByPow_prime hN ha h2
    have x0 : σ * t ≠ 0 := mul_ne_zero hσ t0
    have e2 := mm_add_mm_neg hp x0
    simp only [wW]
    rw [← e, ← ht, e1, show σ * (-a' * t) = -(σ * t) * a' by ring, mm_mul_of_memPowersMod hp _ h1]
    have : mm N n u (-(σ * t)) = (N : ℤ) - n - 1 - mm N n u (σ * t) := by linarith
    rw [this]
    ring
end

theorem seed (h25 : WeilDeligneTheory.CMCharacterExistence) (hom : Z.ConjActsByNeg) (hp : Par N n u) (hN : N.Prime) {L : Fld} (fL : Fd L)
    (hK : K0 N n u ≤ L) {D : Set (Ideal Zb)} (hD : ∀ P ∈ D, P.IsMaximal ∧ Spl L P)
    (hB : ∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) {σ : ZMod N} (hσ : σ ≠ 0) (φ₀ : Qb →+* ℂ) {e : ℕ}
    (he : ((2 * e : ℕ) : ℤ) = ((n : ℤ) - 1) * ((N : ℤ) - n - 1)) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ) (θ : G → (Ol l)ˣ), (∀ P ∈ D, (l : Zb) ∉ P) ∧
      IsRep (Gal L) (c1 θ) ∧
      (∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
        eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q →
        PadicHodge.D.dR 1 l L Q (c1 θ) fun j => {wW N n u σ φ₀ (ι.toRingHom.comp j)}) ∧
      ∀ P ∈ D, Unram L P (c1 θ) := by
  obtain ⟨B, hB⟩ := hB
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have fk : FiniteDimensional ℚ (kp L) := fL.1.tr.1
  obtain ⟨l, pp, Cp, hX⟩ := ex_prime (L := L) fd hN (B.sup id)
  have : Fact l.Prime := ⟨pp⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have lD : ∀ P ∈ D, (l : Zb) ∉ P := fun P hP lP => by
    have := hB P hP
    simp only [Off, not_forall, not_not] at this
    obtain ⟨p, hb, q, m⟩ := this
    have lt : p < l := lt_of_le_of_lt (Finset.le_sup (f := id) hb) Cp
    exact LocalLiftingRing.B.not_mem_cop (hD P hP).1 m ((Nat.coprime_primes pp q).2 (by omega)) lP
  set A : Set (Ideal Zb) := {P | P ∈ D ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)} with hA
  obtain ⟨T, rT, TA, cov⟩ := hf.reps_ex (kp L) fk A (insert l B) fun P hP => by
    rcases hP with h | h
    · exact ⟨(hD P h).1, fun o => hB P h fun p m => o p (Finset.mem_insert_of_mem m)⟩
    · exact ⟨h.1, fun o => o l (Finset.mem_insert_self _ _) pp h.2⟩
  have spl : ∀ P ∈ A, P.IsMaximal ∧ Spl L P := fun P hP => by
    rcases hP with h | h
    · exact hD P h
    · exact ⟨h.1, fun g hg => (hX P h.1 h.2).1 hg.1⟩
  have exj : ∀ i : T, ∃ j : Qb →+* Ql l, (l : Zb) ∈ i.1 → PadicHodge.Ind j i.1 := fun i => by
    by_cases h : (l : Zb) ∈ i.1
    · obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex i.1 (rT.1 _ i.2) h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨ι.symm.toRingHom.comp φ₀, fun c => absurd c h⟩
  choose J hJ using exj
  let c : T → ℤ := fun i => wW N n u σ φ₀ (ι.toRingHom.comp (J i))
  let ψ : T → G → (Ol l)ˣ := fun i => if (l : Zb) ∈ i.1 then fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-c i) else fun _ => 1
  obtain ⟨θ, r, pl, ine⟩ := exists_crystalline_char_extending_inertia h25 fL (I := T) (fun i => i.1) ψ e (fun i => spl _ (TA _ i.2))
    (fun i i' h => Subtype.ext (rT.2 _ i.2 _ i'.2 h))
    (fun Q m lQ => by
      obtain ⟨t, ht, g, hg, rfl⟩ := cov Q (.inr ⟨m, lQ⟩)
      exact ⟨⟨t, ht⟩, g, hg, rfl⟩)
    (fun i => by
      by_cases h : (l : Zb) ∈ i.1
      · have e1 : ψ i = fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-c i) := if_pos h
        rw [e1]
        have := (IsCrystallineCharOfWeight.eps (k := L) ⟨fd, rT.1 _ i.2, h⟩ (-c i)).1
        exact ⟨this.1.2.2.2, fun _ => this⟩
      · have e1 : ψ i = fun _ => 1 := if_neg h
        rw [e1]
        exact ⟨WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ⟨fun _ _ _ _ => by simp, continuousOn_const.congr fun _ _ => rfl⟩, fun c => absurd c h⟩)
  have ch : ∀ Q : Ideal Zb, TensorProductLifting.IsCh (loc L Q) θ := fun Q =>
    WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 (r.mono inf_le_right)
  have key : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → IsCrystallineCharOfWeight L Q θ fun j => wW N n u σ φ₀ (ι.toRingHom.comp j) := by
    intro Q m lQ
    obtain ⟨t, ht, g, hg, rfl⟩ := cov Q (.inr ⟨m, lQ⟩)
    have lt : (l : Zb) ∈ t := Same.nat (Same.symm ⟨g, hg, rfl⟩) lQ
    obtain ⟨j₁, h1⟩ := (PadicHodge.trans l).ex _ m lQ
    have h2 : PadicHodge.Ind (j₁.comp (g : Qb →+* Qb)) t := fun x => by
      rw [← Ideal.smul_mem_pointwise_smul_iff (a := g), h1]; rfl
    have e2 := t_const hN φ₀ ι (hX t (rT.1 _ ht) lt).2 (hJ ⟨t, ht⟩ lt) h2
    have ci : c ⟨t, ht⟩ = wW N n u σ φ₀ ((ι.toRingHom.comp j₁).comp (g : Qb →+* Qb)) := by
      simp only [c, wW]
      rw [e2]
      rfl
    have wc := w_conj hp hN hom fL hK hσ φ₀ (ι.toRingHom.comp j₁) hg
    set cQ := wW N n u σ φ₀ (ι.toRingHom.comp j₁) with hcQ
    have ii : ∀ h ∈ WeilDeligneTheory.LocalInertiaGroup L (g • t), θ h = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h ^ (-cQ) := fun h hh => by
      have hy : g⁻¹ * h * g ∈ Ine t ⊓ Gal L := ⟨mem_Ine_smul.1 hh.1, hf.inv_conj_mem_gal_of_fd fL hg hh.2⟩
      have e3 := ine ⟨t, ht⟩ _ hy
      have e4 : ψ ⟨t, ht⟩ = fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (-c ⟨t, ht⟩) := if_pos lt
      have e5 : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l (g⁻¹ * h * g) = WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h := by
        rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
      rw [e4] at e3
      simp only [e5] at e3
      have tc := th_conj fL r pl hg hh.2
      by_cases c1 : g ∈ Gal L
      · rw [tc.1 c1, e3, ci, ← wc.1 c1]
      · rw [tc.2 c1, e3, wc.2 c1, ← ci, ← he, ← zpow_neg, ← zpow_add]
        congr 1
        ring
    have cw := IsCrystallineCharOfWeight.ine (IsCrystallineCharOfWeight.eps (k := L) (P := g • t) ⟨fd, m, lQ⟩ (-cQ)) (ch _) ii
    refine cw.charWeight_congr fun j hj => ?_
    have e6 := t_const hN φ₀ ι (hX _ m lQ).2 hj h1
    simp only [hcQ, wW]
    rw [e6, neg_neg]
  refine ⟨l, inferInstance, ι, θ, lD, r, pl, fun Q m lQ => (key Q m lQ).2, fun P hP => ?_⟩
  obtain ⟨t, ht, g, hg, rfl⟩ := cov P (.inl hP)
  have nt : (l : Zb) ∉ t := fun c => lD _ hP (Same.nat ⟨g, hg, rfl⟩ c)
  intro h hh
  have hy : g⁻¹ * h * g ∈ Ine t ⊓ Gal L := ⟨mem_Ine_smul.1 hh.1, hf.inv_conj_mem_gal_of_fd fL hg hh.2⟩
  have e3 := ine ⟨t, ht⟩ _ hy
  have e4 : ψ ⟨t, ht⟩ = fun _ => 1 := if_neg nt
  rw [e4] at e3
  have tc := th_conj fL r pl hg hh.2
  have e5 : θ h = 1 := by
    by_cases c1 : g ∈ Gal L
    · rw [tc.1 c1, e3]
    · have eo : WeilDeligneTheory.A.integralCyclotomicCharacter₂ l h = 1 := by
        apply WeilDeligneTheory.A.uq_injective
        apply Units.ext
        simpa [WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia (hD _ hP).1 (lD _ hP) hh.1
      rw [tc.2 c1, e3, eo]
      simp
  ext i j
  simp [TensorProductLifting.dg, e5]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {n : ℕ}

theorem arith {N : ℕ} (hn : Odd n) (h : n + 1 ≤ N) : ∃ e : ℕ, ((2 * e : ℕ) : ℤ) = ((n : ℤ) - 1) * ((N : ℤ) - n - 1) ∧
    (N - n - 1) + 2 * (n * (n - 1) / 2) + 2 * e = n * (N - 2) := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨m * d, by push_cast; ring, ?_⟩
  have e1 : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
    rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring]
    simp
  have e2 : 2 * m + 1 + 1 + d - (2 * m + 1) - 1 = d := by omega
  have e3 : 2 * m + 1 + 1 + d - 2 = 2 * m + d := by omega
  rw [e1, e2, e3]
  ring

section
variable {l : ℕ} [Fact l.Prime]

theorem psi_val (R : Rep n (Ol l)) (k : ℕ) (θ : G → (Ol l)ˣ) (g : G) :
    ((psiOf R k θ g : Ol l) : Ql l) = eps l g ^ k * (gen R g).val.det * ((θ g : Ol l) : Ql l)⁻¹ := by
  rw [← WeilDeligneTheory.A.coe_integralUnit_inclusion, psiOf, map_mul, map_mul, map_zpow, map_inv, Units.val_mul, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter,
    coe_detChar_eq_det, zpow_natCast]

theorem c1_one {a : G → (Ol l)ˣ} {g : G} (h : c1 a g = 1) : a g = 1 := by
  have := congrArg (fun x : GL (Fin 1) (Ol l) => x.val 0 0) h
  apply Units.ext
  simpa [TensorProductLifting.dg] using this

theorem epsO_eq_one_of_mem_inertia {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) :
    WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g = 1 := by
  apply WeilDeligneTheory.A.uq_injective
  apply Units.ext
  simpa [WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP hl hg

theorem psi_unr {L : Fld} {R : Rep n (Ol l)} {k : ℕ} {θ : G → (Ol l)ˣ} {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hR : Unram L P R) (hθ : Unram L P (c1 θ)) : Unram L P (c1 (psiOf R k θ)) := fun g hg => by
  have e : psiOf R k θ g = 1 := by
    rw [psiOf, epsO_eq_one_of_mem_inertia hP hl hg.1, c1_one (unram_c1_dl hR g hg), c1_one (hθ g hg)]
    simp
  ext i j
  simp [TensorProductLifting.dg, e]

theorem psi_pol {N k e : ℕ} {L : Fld} {R : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (fL : Fd L) (hr : IsRep (Gal L) R)
    (pol : IsPolarisedOnTraces₂ (N - 2) (kp L) L (eps l) (gen R)) (ι : Ql l ≃+* ℂ)
    (hθ : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∀ g ∈ Gal L,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    (ar : (N - n - 1) + 2 * k + 2 * e = n * (N - 2)) {s g : G} (hs : s ∈ Gal (kp L)) (hs' : s ∉ Gal L)
    (hg : g ∈ Gal L) :
    eps l g ^ (N - n - 1) * (((psiOf R k θ g : Ol l) : Ql l) * ((psiOf R k θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1 := by
  have hA := dl_polarisation fL.1 hr pol ι hs hs' hg
  have hB := hθ s hs hs' g hg
  have et : eps l (s * g * s⁻¹) = eps l g := by simpa using GaloisComparison.eps_conj l s⁻¹ g
  rw [coe_detChar_eq_det, coe_detChar_eq_det] at hA
  rw [psi_val, psi_val, et]
  set E := eps l g
  set D := (gen R g).val.det
  set D' := (gen R (s * g * s⁻¹)).val.det
  set a := ((θ g : Ol l) : Ql l)
  set b := ((θ (s * g * s⁻¹) : Ol l) : Ql l)
  have hT : (a * b)⁻¹ = E ^ (2 * e) := inv_eq_of_mul_eq_one_left hB
  calc E ^ (N - n - 1) * (E ^ k * D * a⁻¹ * (E ^ k * D' * b⁻¹))
      = E ^ (N - n - 1 + 2 * k) * (D * D') * (a * b)⁻¹ := by rw [mul_inv]; ring
    _ = E ^ (N - n - 1 + 2 * k + 2 * e) * (D * D') := by rw [hT]; ring
    _ = 1 := by rw [ar, hA]

theorem eps_inv {L : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob L P φ) :
    eps l φ⁻¹ = ((GaloisComparison.qq L P : ℕ) : Ql l)⁻¹ := by
  have e := GaloisComparison.eps_mul l φ φ⁻¹
  rw [mul_inv_cancel, GaloisComparison.eps_one, LocalLiftingRing.B.eps_frob hP hl hφ] at e
  exact eq_inv_of_mul_eq_one_right e.symm
end

theorem psiOf_compatible {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {ι : Ql l ≃+* ℂ} {ι' : Ql l' ≃+* ℂ} {L : Fld}
    {R : Rep n (Ol l)} {R' : Rep n (Ol l')} {k : ℕ} {θ : G → (Ol l)ˣ} {θ' : G → (Ol l')ˣ} {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hl' : (l' : Zb) ∉ P) {φ : G} (hφ : IsFrob L P φ)
    (hd : ι ((dl R φ⁻¹ : Ol l) : Ql l) = ι' ((dl R' φ⁻¹ : Ol l') : Ql l'))
    (ht : ι ((θ φ⁻¹ : Ol l) : Ql l) = ι' ((θ' φ⁻¹ : Ol l') : Ql l')) :
    ι ((psiOf R k θ φ⁻¹ : Ol l) : Ql l) = ι' ((psiOf R' k θ' φ⁻¹ : Ol l') : Ql l') := by
  rw [coe_detChar_eq_det, coe_detChar_eq_det] at hd
  rw [psi_val, psi_val, eps_inv hP hl hφ, eps_inv hP hl' hφ]
  simp only [map_mul, map_pow, map_inv₀, map_natCast, hd, ht]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Z
open PolarisedDeformation CyclotomicEmbeddingExponent

theorem psiEx_of (stk : StickelbergerHodgeTateWeights) (chw : ChW) (cmCharacterExistence_of_cft : WeilDeligneTheory.CMCharacterExistence) : PsiEx := by
  intro N n u φ₀ J Fm L _ c D hpar hN fL hK cL c0 hD hDN hB
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨σ, hσ, S⟩ := stk
  have σ0 : (σ : ZMod N) ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have cL' : c ∈ L := fL.1.le cL
  have N0 := hN.pos
  have hdvd : n ∣ N - 1 := by
    rw [← hpar.ord]
    refine orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one fun e => ?_)
    have := upow hpar
    rw [e, zero_pow hpar.np.ne_zero] at this
    exact zero_ne_one this
  have hle : n + 1 ≤ N := by
    have := Nat.le_of_dvd (by have := hpar.three; omega) hdvd
    have := hN.one_lt
    omega
  obtain ⟨e, he, ar⟩ := arith (N := N) (hpar.np.odd_of_ne_two hpar.n2) hle
  obtain ⟨l₀, f₀, ι₀, θ, lD, r, pl, dr, un⟩ := seed cmCharacterExistence_of_cft omNeg hpar hN fL hK hD hB σ0 φ₀ he
  obtain ⟨B, hC⟩ := chw l₀ L ι₀ e θ (wW N n u (σ : ZMod N) φ₀) fL r pl dr
  let k := n * (n - 1) / 2
  let th : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → G → (Ol l)ˣ := fun l _ ι => (hC l ι).choose
  let ψ : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → G → (Ol l)ˣ := fun l _ ι =>
    if h : ¬ l ∣ N then psiOf ((Fm l (jOf ι φ₀) N u hpar h).R 1 0) k (th l ι) else fun _ => 1
  have eψ : ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (h : ¬ l ∣ N),
      ψ l ι = psiOf ((Fm l (jOf ι φ₀) N u hpar h).R 1 0) k (th l ι) := fun l _ ι h => dif_pos h
  have unR : ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (h : ¬ l ∣ N) (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
      (N : Zb) ∉ P → Unram L P ((Fm l (jOf ι φ₀) N u hpar h).R 1 0) := fun l _ ι h P hP hl hNP =>
    (Fm l (jOf ι φ₀) N u hpar h).unr L 1 0 P 1 0 fd hK (one_mem _) (zero_mem _) hP hl hNP (good10 hP N0)
  refine ⟨ψ, B, fun l _ ι hl => ?_⟩
  set F := Fm l (jOf ι φ₀) N u hpar hl with hF
  obtain ⟨t1, t2, t3, t4, t5⟩ := (hC l ι).choose_spec
  have rR := isRep_fermatFibre_one F fd hK N0
  rw [eψ l ι hl]
  refine ⟨WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isWeilCharacter_mul (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter _) (isCh_dl rR))
    (WeilDeligneTheory.A.isWeilCharacter_inv (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 t1))), fun s hs hs' g hg => ?_, fun P hP lP => ?_, fun l' _ ι' hl' => ?_,
    fun lB hl₂ h1 _ P hP lP => ?_⟩
  · have pol := F.pol L 1 0 fd hK fL.1 (one_mem _) (zero_mem _) one_ne_zero (by simp [zero_pow hN.ne_zero])
      (omNeg L N n u fL hpar hN hK)
    exact psi_pol fL rR pol ι t2 ar hs hs' hg
  · exact psi_unr (hD P hP).1 lP (unR l ι hl P (hD P hP).1 lP (hDN P hP))
      (t4 P (hD P hP).1 (lD P hP) lP (un P hP))
  · rw [eψ l' ι' hl']
    obtain ⟨-, -, ⟨B₁, b₁⟩, -, -⟩ := (hC l ι).choose_spec
    obtain ⟨-, -, ⟨B₂, b₂⟩, -, -⟩ := (hC l' ι').choose_spec
    refine ⟨B₁ ∪ B₂ ∪ {l₀, N}, fun P hP o lP lP' => ?_⟩
    have o1 : Off B₁ P := fun p m => o p (by simp [m])
    have o2 : Off B₂ P := fun p m => o p (by simp [m])
    have lP₀ : (l₀ : Zb) ∉ P := o l₀ (by simp) f₀.out
    have NP : (N : Zb) ∉ P := o N (by simp) hN
    obtain ⟨-, u1, c1⟩ := b₁ P hP o1 lP₀ lP
    obtain ⟨-, -, c2⟩ := b₂ P hP o2 lP₀ lP'
    refine ⟨psi_unr hP lP (unR l ι hl P hP lP NP) u1, fun φ hφ => ?_⟩
    exact psiOf_compatible hP lP lP' hφ
      (det_frob_compatible_of_prime F (Fm l' (jOf ι' φ₀) N u hpar hl') hpar hN fd hK hP lP lP' NP hφ)
      ((c1 φ hφ).symm.trans (c2 φ hφ))
  · obtain ⟨c3, d3⟩ := t5 lB P hP lP
    have H : ∀ a : Fin N → ZMod N, (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
        PadicHodge.D.dR 1 l (cyc N) P (c1 ((J l (jOf ι φ₀)).th N N a)) fun τ =>
          {wt N N a ((σ : ZMod N) * tOf N τ (jOf ι φ₀))} := fun a a0 as P hP lP =>
      S l (jOf ι φ₀) (J l (jOf ι φ₀)) N N a N0 h1 (by have := hpar.three; omega) a0 as P hP lP
    exact twisted_fermatFibre_deRham_local_prime hpar hN hl h1 σ0 F H fd hK cL' c0 hP lP ⟨c3, d3⟩
end DworkFamily.Z

end
end
