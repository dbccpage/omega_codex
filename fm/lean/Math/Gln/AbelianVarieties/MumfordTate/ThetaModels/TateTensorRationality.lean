import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointTateTensors
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateTensors.CyclotomicSummand
import Gln.AbelianVarieties.MumfordTate.ThetaModels.ShortFixedTensors
import Gln.AbelianVarieties.MumfordTate.ThetaModels.KleinThetaSystem
import Gln.AbelianVarieties.MumfordTate.ThetaModels.KleinTateTensors
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

section
variable {n m j : ℕ} {K : IntermediateField ℚ ℂ} {X : GalRep K n}

theorem gr_dvd {M N : ℕ} (d : M ∣ N) (hN : N ≠ 0) {γ} {w : Ten ℤ (Fin m) n}
    (h : FixMod X N γ j w) : FixMod X M γ j w := by
  have h1 := ev_map (ZMod.castHom d (ZMod M)) (fun i => (w i : ZMod N)) (X.r N γ)
  rw [h] at h1
  simp only [map_intCast, X.rep_castHom_compatible d hN, Pi.smul_apply, smul_eq_mul, map_mul, map_pow,
    castHom_character_of_dvd X d hN] at h1
  exact h1.symm

theorem tensor_fixedMod_primePow_of_short (h : ∀ l l' : ℕ, l.Prime → l'.Prime → GrShort X m j l l') {l : ℕ}
    (hl : l.Prime) {δ : ℝ} (hδ : 0 < δ) : ∃ ν₁ : ℕ, ∀ ν ≥ ν₁, ∀ x : Ten ℤ (Fin m) n,
      (∀ γ, FixMod X (l ^ ν) γ j x) → (∀ i, |(x i : ℝ)| ≤ ((l ^ ν : ℕ) : ℝ) ^ (1 - δ)) →
      ∀ p b : ℕ, p.Prime → ∀ γ, FixMod X (p ^ b) γ j x := by
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨a₀, h0⟩ := h l l hl hl 0 _ hδ'
  refine ⟨a₀, fun ν hν x hx hs p b hp => ?_⟩
  have short : ∀ (a c : ℕ), ν ≤ a → c ≠ 0 → ∀ i,
      |(x i : ℝ)| ≤ ((l ^ a * c : ℕ) : ℝ) ^ (1 - min δ 1) := by
    intro a c ha hc i
    have h1 : (1 : ℝ) ≤ ((l ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hl.pos
    refine (hs i).trans ((Real.rpow_le_rpow_of_exponent_le h1
      (sub_le_sub_left (min_le_left δ 1) 1)).trans (Real.rpow_le_rpow (by linarith) ?_ ?_))
    · exact_mod_cast (Nat.pow_le_pow_right hl.pos ha).trans
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc))
    · linarith [min_le_right δ 1]
  have up : ∀ a, ν ≤ a → ∀ γ, FixMod X (l ^ a) γ j x := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact hx
    | succ a ha ih =>
      have := h0 a (le_trans hν ha) x (by rwa [pow_zero, mul_one]) (short a _ ha (by simp))
      rwa [pow_zero, mul_one, ← pow_succ] at this
  have all : ∀ b, ∃ a₁, ∀ a, a₁ ≤ a → ∀ γ, FixMod X (l ^ a * p ^ b) γ j x := by
    intro b
    induction b with
    | zero => exact ⟨ν, fun a ha => by rw [pow_zero, mul_one]; exact up a ha⟩
    | succ b ih =>
      obtain ⟨a₁, h1⟩ := ih
      obtain ⟨a₂, h2⟩ := h l p hl hp b _ hδ'
      refine ⟨max ν (max a₁ a₂), fun a ha => ?_⟩
      simp only [max_le_iff] at ha
      have := h2 a ha.2.2 x (h1 a ha.2.1) (short a _ ha.1 (pow_ne_zero _ hp.ne_zero))
      rwa [mul_assoc, ← pow_succ] at this
  obtain ⟨a, ha⟩ := all b
  exact fun γ => gr_dvd (Dvd.intro_left _ rfl)
    (mul_ne_zero (pow_ne_zero _ hl.ne_zero) (pow_ne_zero _ hp.ne_zero)) (ha a le_rfl γ)


theorem baseChange_eq_padicSpan (W : Submodule ℚ (Ten ℚ (Fin m) n)) (l : ℕ) [Fact l.Prime] :
    bc ℚ_[l] W = padicSpan W l := by
  simp only [bc, padicSpan, eq_ratCast]

theorem gr_span (h : ∀ l l' : ℕ, l.Prime → l'.Prime → GrShort X m j l l') :
    ∃ W : Submodule ℚ (Ten ℚ (Fin m) n), ∀ (l : ℕ) [Fact l.Prime] e,
      e ∈ padicSpan W l ↔ ∀ γ R, Lim X l γ R → ev e R = chi l γ ^ j • e := by
  let W : Submodule ℚ (Ten ℚ (Fin m) n) := Submodule.span ℚ
    {w | ∃ x : Ten ℤ (Fin m) n, (∀ p b : ℕ, p.Prime → ∀ γ, FixMod X (p ^ b) γ j x) ∧
      w = fun i => (x i : ℚ)}
  refine ⟨W, fun l hl => ?_⟩
  let S : Submodule ℚ_[l] (Ten ℚ_[l] (Fin m) n) :=
    { carrier := {e | ∀ γ R, Lim X l γ R → ev e R = chi l γ ^ j • e}
      zero_mem' := fun γ R _ => by funext i; simp [ev]
      add_mem' := fun {a b} ha hb γ R hR => by
        obtain ⟨L, hL⟩ := exists_evLin (J := Fin m) R
        rw [← hL, map_add, hL, hL, ha γ R hR, hb γ R hR, smul_add]
      smul_mem' := fun c a ha γ R hR => by
        obtain ⟨L, hL⟩ := exists_evLin (J := Fin m) R
        rw [← hL, map_smul, hL, ha γ R hR, smul_comm] }
  suffices H : padicSpan W l = S by rw [H]; exact fun e => Iff.rfl
  have le : padicSpan W l ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    change (fun i => ((w i : ℚ) : ℚ_[l])) ∈ S
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      rintro γ _ ⟨R, rfl, hR⟩
      simp only [Rat.cast_intCast]
      exact (fixMod_iff X hR j x).1 fun ν => hx l ν hl.out γ
    | zero => convert S.zero_mem using 1; ext; simp
    | add a b _ _ ha hb => convert S.add_mem ha hb using 1; ext; simp
    | smul c a _ ha => convert S.smul_mem (c : ℚ_[l]) ha using 1; ext; simp
  refine Submodule.eq_of_le_of_finrank_le le ?_
  rw [finrank_padicSpan]
  by_contra hlt
  obtain ⟨δ, hδ, ν₀, h0⟩ := exists_short l S W (not_le.1 hlt)
  obtain ⟨ν₁, h1⟩ := tensor_fixedMod_primePow_of_short h hl.out hδ
  obtain ⟨x, hxW, hs, s, hsS, hsx⟩ := h0 (max ν₀ ν₁) (le_max_left _ _)
  refine hxW (Submodule.subset_span ⟨x, h1 _ (le_max_right ν₀ ν₁) x (fun γ => ?_) hs, rfl⟩)
  obtain ⟨R, hR⟩ := exists_limit X l γ
  have h2 := (ev_map (PadicInt.Coe.ringHom (p := l)) s R).trans (hsS γ _ ⟨R, rfl, hR⟩)
  have h3 : ∀ i, ev s R i = (cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]) ^ j * s i := fun i =>
    Subtype.ext ((congrFun h2 i).trans (by simp [chi]))
  have h4 := ev_map (PadicInt.toZModPow (max ν₀ ν₁)) s R
  simp only [h3, hR, map_mul, map_pow, toZModPow_cyclotomicCharacter₂ X, hsx] at h4
  exact h4.symm

end

theorem gr_step (core : CoreGen) (z : Pt g) (hg : 0 < g) {ι : Type} [Fintype ι]
    {F : IntermediateField ℚ ℂ} [NumberField F] (hle : z.K ≤ F) (hI : I ∈ F)
    (Θ : Klein F (g + g) g ι fun σ N U => ∀ γ : ℂ ≃ₐ[z.K] ℂ, γ.toRingEquiv = σ →
      U.map (Int.cast : ℤ → ZMod N) = z.X.r N γ) (hJ : Θ.Jets) (m j : ℕ) :
    ∃ W : Submodule ℚ (Ten ℚ (Fin m) (g + g)), ∀ (l : ℕ) [Fact l.Prime] e,
      e ∈ padicSpan W l ↔ EigOn z.X l F (fun γ => chi l γ ^ j) e := by
  obtain ⟨Y, ⟨T⟩, hrel⟩ := Θ.exists_thetaSystem_of_klein (by omega) hJ
  have hr : ∀ (δ : ℂ ≃ₐ[F] ℂ) (γ : ℂ ≃ₐ[z.K] ℂ), γ.toRingEquiv = δ.toRingEquiv → ∀ N, N ≠ 0 →
      Y.r N δ = z.X.r N γ := fun δ γ e N hN => by
    obtain ⟨U, h1, h2⟩ := hrel δ N hN
    rw [← h2, h1 γ e]
  let dn : (ℂ ≃ₐ[F] ℂ) → ℂ ≃ₐ[z.K] ℂ := fun δ =>
    AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun x => δ.commutes ⟨x, hle x.2⟩
  obtain ⟨W, hW⟩ := gr_span (X := Y) (m := m) (j := j) fun l l' hl hl' =>
    gr_short core hI hg Y (fun N hN δ => by
      have : NeZero N := ⟨hN⟩
      rw [hr δ (dn δ) rfl N hN, z.similitude hN, ← character_eq_of_apply_rootOfUnity Y hN δ (z.X.χ_spec N hN (dn δ)),
        ZMod.natCast_zmod_val]) hl hl' (T.torsionData hI hl hl') m j
  refine ⟨W, fun l hl e => (hW l e).trans ⟨fun h γ hγ R hR => ?_, fun h δ R hR => ?_⟩⟩
  · obtain ⟨R₀, a, b⟩ := hR
    exact h (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => hγ x x.2) R
      ⟨R₀, a, fun ν => (b ν).trans (hr _ γ rfl _ (pow_ne_zero _ hl.out.ne_zero)).symm⟩
  · obtain ⟨R₀, a, b⟩ := hR
    exact h (dn δ) (fun x hx => δ.commutes ⟨x, hx⟩) R
      ⟨R₀, a, fun ν => (b ν).trans (hr δ _ rfl _ (pow_ne_zero _ hl.out.ne_zero))⟩

theorem Pt.ratAll (core : CoreGen) (z : Pt g) : RatAll z.X := by
  intro m j
  have hg : 0 < g := Nat.pos_of_ne_zero (by
    rintro rfl
    exact z.X.ψ_ne (Matrix.ext fun i => i.elim0))
  obtain ⟨F, nf, Θ, hle, -⟩ := z.klein
  obtain ⟨K₁, nf, Θ₁, h₁, hJ⟩ := Θ.exists_jets
  let S : Set (Submodule ℚ (Ten ℚ (Fin m) (g + g))) := {W | ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ K₁ ≤ L ∧ I ∈ L ∧ ∀ (l : ℕ) [Fact l.Prime] e,
      e ∈ padicSpan W l ↔ EigOn z.X l L (fun γ => chi l γ ^ j) e}
  have step : ∀ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L → K₁ ≤ L → I ∈ L →
      ∃ W : Submodule ℚ (Ten ℚ (Fin m) (g + g)), ∀ (l : ℕ) [Fact l.Prime] e,
        e ∈ padicSpan W l ↔ EigOn z.X l L (fun γ => chi l γ ^ j) e := by
    intro L hL h hI
    haveI : NumberField L := { to_finiteDimensional := hL }
    obtain ⟨Θ', -, -, -, -, hj⟩ := Θ₁.extend h
    exact gr_step core z hg (hle.trans (h₁.trans h)) hI Θ' (hj hJ) m j
  have hS : S.Nonempty := by
    have hi : IsIntegral ℚ I := by
      refine IsIntegral.of_pow two_pos ?_
      rw [I_sq]; exact isIntegral_one.neg
    haveI := IntermediateField.adjoin.finiteDimensional hi
    have hI : I ∈ K₁ ⊔ IntermediateField.adjoin ℚ {I} :=
      (le_sup_right : _ ≤ K₁ ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ I)
    obtain ⟨W, hW⟩ := step _ (IntermediateField.finiteDimensional_sup _ _) le_sup_left hI
    exact ⟨W, _, IntermediateField.finiteDimensional_sup _ _, le_sup_left, hI, hW⟩
  obtain ⟨W, ⟨F₀, hF₀, h0, hI, hW⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance S hS
  refine ⟨W, ⟨F₀, hF₀, fun γ hγ w hw N hN => fixMod_of_prime_pow (fun p k hp => ?_) hN⟩,
    fun l hl e => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨R, hR⟩ := exists_limit z.X p γ
    have := (hW p _).1 ((mem_of_mem_padicSpan p).2 hw) γ hγ _ ⟨R, rfl, hR⟩
    simp only [Rat.cast_intCast] at this
    exact (fixMod_iff z.X hR j w).2 this k
  rw [baseChange_eq_padicSpan]
  refine ⟨?_, fun h => ⟨F₀, hF₀, (hW l e).1 h⟩⟩
  rintro ⟨L, hL, hw⟩
  have hI' : I ∈ F₀ ⊔ L := (le_sup_left : _ ≤ F₀ ⊔ L) hI
  obtain ⟨W', hW'⟩ := step _ (IntermediateField.finiteDimensional_sup F₀ L)
    (h0.trans le_sup_left) hI'
  have h2 : W ≤ W' := fun v hv => (mem_of_mem_padicSpan l).1 ((hW' l _).2 fun γ hγ =>
    (hW l _).1 ((mem_of_mem_padicSpan l).2 hv) γ fun x hx => hγ x ((le_sup_left : _ ≤ F₀ ⊔ L) hx))
  rw [h2.eq_of_not_lt (hmax W'
    ⟨_, IntermediateField.finiteDimensional_sup F₀ L, h0.trans le_sup_left, hI', hW'⟩)]
  exact (hW' l e).2 fun γ hγ => hw γ fun x hx => hγ x ((le_sup_right : _ ≤ F₀ ⊔ L) hx)

end MumfordTateTateForms
