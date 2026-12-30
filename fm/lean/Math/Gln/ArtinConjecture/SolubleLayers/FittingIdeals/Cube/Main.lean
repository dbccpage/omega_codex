import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Arithmetic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Maps
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.LinearAlgebra
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Defs
namespace ArtinSoluble.R.Cube

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {B L : D.Layer} {Q : Finset D.Probe} {Al : Set (Place p)}

def layers (B : D.Layer) (Q : Finset D.Probe) (Al : Set (Place p)) : Set D.Layer :=
  {L | L ≤ B ∧ L.Splits Q ∧ UnramOutside B.U L.U Al}

theorem self_mem_layers (hQ : B.Splits Q) : B ∈ layers B Q Al := ⟨le_rfl, hQ, fun _ _ => inf_le_right⟩

theorem inf_mem_layers {L' : D.Layer} (h : L ∈ layers B Q Al) (h' : L' ∈ layers B Q Al) : L ⊓ L' ∈ layers B Q Al :=
  ⟨inf_le_left.trans h.1, ⟨h.2.1.1, fun q hq _ hg => ⟨h.2.1.2 q hq hg, h'.2.1.2 q hq hg⟩⟩,
    fun w hw _ hg => ⟨h.2.2 w hw hg, h'.2.2 w hw hg⟩⟩

theorem mem_layers_of_le {L' : D.Layer} (h : L ∈ layers B Q Al) (h1 : L ≤ L') (h2 : L' ≤ B) : L' ∈ layers B Q Al :=
  ⟨h2, ⟨h.2.1.1, fun q hq _ hg => h1 (h.2.1.2 q hq hg)⟩, fun w hw _ hg => h1 (h.2.2 w hw hg)⟩

theorem sup_mem_layers {L' : D.Layer} (h : L ∈ layers B Q Al) (h' : L' ∈ layers B Q Al) : L ⊔ L' ∈ layers B Q Al :=
  mem_layers_of_le h le_sup_left (sup_le h.1 h'.1)

variable (D) in
structure Allowed (Al : Set (Place p)) : Prop where
  stable : IsStable D.Kc Al
  good : ∀ w ∈ Al, w ∉ pPlaces p → D.Good w
  plenty : Plenty D.K Al

theorem primesUnderProbes_isPrimeSet (Q : Finset D.Probe) : IsPrimeSet D.Kc (Setting.primesUnderProbes Q) := by
  refine ⟨?_, (Q.finite_toSet.image fun q => q.w.char).subset ?_⟩
  · rintro g hg _ ⟨q, hq, h, hh, rfl⟩
    refine ⟨q, hq, ?_⟩
    rcases D.mem_Kc.1 (inv_mem (mul_mem hg (D.setting_le_conjugationFixedField hh))) with k | k
    · exact ⟨g * h, inv_mem_iff.1 k, mul_smul _ _ _⟩
    · obtain ⟨n, hn, e⟩ := q.c_fixes
      refine ⟨g * h * (D.c * n), ?_, by rw [mul_smul, Place.mem_D.1 e, mul_smul]⟩
      simpa [mul_assoc] using D.K.toSubgroup.mul_mem (inv_mem k) (D.N_le_K hn)
  · rintro _ ⟨_, ⟨q, hq, h, -, rfl⟩, rfl⟩
    exact ⟨q, hq, by simp⟩

theorem layer_pow (L : D.Layer) : ∃ k : ℕ, ∀ g ∈ D.Kω, g ^ p ^ k ∈ L.U := by
  obtain ⟨U, hU, h⟩ := exists_isGalPExt_subset (p := p) (H := D.Kω.toSubgroup) D.Kω.isOpen L.U.isOpen
    fun _ hg => L.N_le hg
  exact hU.pow_mem.imp fun k hk g hg => h (hk g hg)

theorem cls_eq (hA : Allowed D Al) (hQ : B.Splits Q) :
    cls p Place.D Place.I D.Kc B.U Al (Setting.primesUnderProbes Q) = (fun L : D.Layer => L.U.toSubgroup) '' layers B Q Al := by
  ext N
  constructor
  · rintro ⟨h, hn⟩
    have hle : N ≤ D.Kω := fun g hg => B.le_Kω (h.le hg)
    refine ⟨⟨⟨N, h.isOpen⟩, hle, ?_, hn, fun w a b g hg => ?_⟩, ⟨h.le, ⟨hQ.1, fun q hq g hg => ?_⟩, h.unr⟩, rfl⟩
    · obtain ⟨k, hk⟩ := layer_pow B
      obtain ⟨l, hl⟩ := h.pow
      exact IsGalPExt.proPKer_le ⟨h.isOpen, hle, fun g hg => hn g (D.setting_le_conjugationFixedField (D.Kω_le_K hg)), k + l, fun g hg => by
        rw [pow_add, pow_mul]; exact hl _ (hk g hg)⟩
    · exact h.unr w (fun c => b (hA.good w c a)) ⟨hg.1, B.unram w a b hg⟩
    · exact h.split q.w ⟨q, hq, Place.mem_prime_self _ _⟩ ⟨hg.1, hQ.2 q hq hg⟩
  · rintro ⟨L, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨⟨h1, L.U.isOpen, (layer_pow L).imp fun k hk g hg => hk g (B.le_Kω hg), h3, ?_⟩, L.conj_mem⟩
    rintro _ ⟨q, hq, h, hh, rfl⟩ g hg
    simpa [mul_assoc] using L.conj_mem h (D.setting_le_conjugationFixedField hh) _ (h2.2 q hq
      ⟨Place.mem_D_smul.1 hg.1, D.K.toSubgroup.mul_mem (mul_mem (inv_mem hh) (B.le_K hg.2)) hh⟩)

theorem exists_witness (hL : L.Safe) {S : Set (Place p)} (hS : IsPrimeSet L.U S) :
    ∃ Z, IsPrimeSet D.Kc Z ∧ Disjoint Z S ∧ (∀ w ∈ Z, w.D ≤ L.U) ∧ ∀ L' : D.Layer, (∀ w ∈ Z, w.D ≤ L'.U) → L'.Safe := by
  obtain ⟨s, hs, gen⟩ := exists_generators (K := L.U) (isLevel_pPlaces _).toIsPrimeSet
  choose q q1 q2 _ q3 _ q4 _ q5 using fun g : s => chebotarev hS (hs g g.2) (Set.countable_singleton D.K1)
  have F : ∀ (L : D.Layer) {g}, g ∈ L.U → g ∈ D.F := fun L _ h => D.K_le_F (L.le_K h)
  refine ⟨primesOf D.Kc (Set.range fun g => (q g).w), isPrimeSet_primesOf _ ((Set.finite_range _).image _),
    Set.disjoint_left.2 ?_, ?_, fun L' hL' => ?_⟩
  · rintro _ ⟨_, ⟨g, rfl⟩, h, -, rfl⟩
    exact q3 g h
  · rintro _ ⟨_, ⟨g, rfl⟩, h, hh, rfl⟩ x hx
    simpa [mul_assoc] using L.conj_mem h hh _ (q2 g (Place.mem_D_smul.1 hx))
  have ri : ∀ (L : D.Layer) {g}, g ∈ L.U → D.rot g⁻¹ = -D.rot g := fun L g h =>
    eq_neg_of_add_eq_zero_right (by rw [← D.rot_mul_Kω (L.le_Kω h) (inv_mem (F L h))]; simp)
  let M : Subgroup (𝔾 p) :=
    { carrier := {g | g ∈ L.U ∧ ∃ l ∈ L'.U, D.rot l = D.rot g ∧ eps p l = eps p g}
      one_mem' := ⟨one_mem _, 1, one_mem _, rfl, rfl⟩
      mul_mem' := fun ⟨a, l, b, c, d⟩ ⟨a', l', b', c', d'⟩ => ⟨mul_mem a a', l * l', mul_mem b b', by
        rw [D.rot_mul_Kω (L.le_Kω a) (F L a'), D.rot_mul_Kω (L'.le_Kω b) (F L' b'), c, c'], by simp [d, d']⟩
      inv_mem' := fun ⟨a, l, b, c, d⟩ => ⟨inv_mem a, l⁻¹, inv_mem b, by rw [ri L a, ri L' b, c], by simp [d]⟩ }
  have hM : (L ⊓ L').U.toSubgroup ≤ M := fun g hg => ⟨hg.1, g, hg.2, rfl, rfl⟩
  have oM := Subgroup.isOpen_mono hM (L ⊓ L').U.isOpen
  have e := gen ⟨M, oM⟩ ⟨oM, fun g hg => hg.1, fun h hh g ⟨a, l, b, c, d⟩ =>
      ⟨L.conj_mem h (D.setting_le_conjugationFixedField (L.le_K hh)) g a, l, b, by
        simp [D.rot_conj (F L hh) (L.le_Kω a), (D.mem_Kω.1 (L.le_Kω hh)).2, c], by simp [d]⟩,
      (layer_pow (L ⊓ L')).imp fun k hk g hg => hM (hk g (L.le_Kω hg))⟩
    (fun w hw g hg => ⟨hg.2, 1, one_mem _, by simp [(D.mem_K1.1 (D.K1_unram w ⟨hg.1, F L hg.2⟩)).2],
      by simp [Place.eps_eq_one_of_mem_I hw hg.1]⟩)
  have : L.U.toSubgroup ≤ M := e.ge.trans (sup_le ((Subgroup.closure_le _).2 fun g hg =>
    ⟨hs g hg, (q ⟨g, hg⟩).φ, hL' (q ⟨g, hg⟩).w ⟨_, ⟨_, rfl⟩, 1, one_mem _, one_smul _ _⟩ (q1 _).isFrob.mem_D, by
      have k := (q5 ⟨g, hg⟩ _ rfl).2
      simpa [(D.mem_K1.1 k).2] using D.rot_mul_Kω (L.le_Kω (hs g hg)) (D.K_le_F (D.K1_le_K k)), q4 _⟩) le_rfl)
  intro g hg
  obtain ⟨l, a, b, c⟩ := hL g hg
  exact b ▸ c ▸ (this a).2

theorem hasMaps (hA : Allowed D Al) (hB : B.Safe) (hQ : B.Splits Q) :
    HasMaps p B.U ((fun L : D.Layer => L.U.toSubgroup) '' layers B Q Al)
      fun N => ∀ g ∈ D.Kω, ∃ l ∈ N, D.rot l = D.rot g ∧ eps p l = eps p g := by
  have hK : B.U.toSubgroup ≤ D.K := B.le_K
  have hKc : B.U.toSubgroup ≤ D.Kc := B.le_K.trans D.setting_le_conjugationFixedField
  have X := arith D.p_ne_two (D.K_complex.mono hK) (fun g hg => D.eps_K g (hK hg)) (hA.stable.mono hKc) (by
    obtain ⟨𝒜, a, b, c⟩ := hA.plenty
    exact ⟨𝒜, a, fun g hg => b (hK hg), fun w φ h1 h2 h3 =>
      c w φ h1 (h2.trans hK) ((Place.Split.isFrob_iff (inf_le_left.trans h2) hK).1 h3)⟩)
  rw [← cls_eq hA hQ]
  refine X.hasMaps hKc ?_ hB (fun _ hg _ => hA.stable.smul_mem_iff hg)
    (fun _ hg _ => (primesUnderProbes_isPrimeSet Q).stable.smul_mem_iff hg) ((primesUnderProbes_isPrimeSet Q).mono hKc) ?_ <;>
    rw [cls_eq hA hQ]
  · exact ⟨B, self_mem_layers hQ, rfl⟩
  rintro _ ⟨L, hL, rfl⟩ sL S hS
  obtain ⟨Z, a, b, c, d⟩ := exists_witness (L := L) sL (hS.mono hL.1)
  refine ⟨Z, a.mono hKc, b, fun _ hg _ => a.stable.smul_mem_iff hg, fun w hw => inf_le_left.trans (c w hw), ?_⟩
  rintro _ ⟨L', -, rfl⟩ h
  exact d L' fun w hw g hg => h w hw ⟨hg, hL.1 (c w hw hg)⟩

theorem hasCubes (hA : Allowed D Al) (hB : B.Safe) (hQ : B.Splits Q) (A : Type) [CommRing A] {I : Type} (Q' : Finset I) :
    HasCubes p (layers B Q Al) Setting.Layer.Safe fun L => Bundle.fn A L.sub Q' A where
  nonempty := ⟨B, self_mem_layers hQ⟩
  inf_mem _ a _ b := inf_mem_layers a b
  anti _ _ h _ hv := ⟨hv.1, fun i g n hn => hv.2 i g n (h hn)⟩
  pure L _ a η h := by
    have : ∀ x : A, ∃ y : A, (x = 0 → y = 0) ∧ (a ∣ x → a * y = x) := fun x => by
      by_cases h : x ≠ 0 ∧ a ∣ x
      · exact ⟨_, fun e => (h.1 e).elim, fun _ => h.2.choose_spec.symm⟩
      · exact ⟨0, fun _ => rfl, fun d => by simp_all⟩
    choose d d0 d1 using this
    exact ⟨fun i g => d (a * η i g), ⟨fun i hi g => d0 _ (h.1 i hi g), fun i g n hn => congrArg d (h.2 i g n hn)⟩,
      funext₂ fun i g => d1 _ (dvd_mul_right _ _)⟩
  cube L hL m := by
    obtain ⟨E, _, s, f, fB, h1, h2, h3⟩ := hasMaps hA hB hQ _ ⟨L, hL, rfl⟩ m
    let F (e : E) (g : D.GK) : D.GK := ⟨f e g, by simpa using D.K.toSubgroup.mul_mem g.2 (B.le_K (fB e g))⟩
    let φ (e : E) : (I → D.GK → A) →ₗ[A] I → D.GK → A := (s e : A) • (LinearMap.funLeft A A (F e)).compLeft I
    have eφ : ∀ e θ i g, φ e θ i g = s e * θ i (F e g) := fun _ _ _ _ => rfl
    have key : ∀ e (L L' : D.Layer), (∀ g, ∀ n ∈ L'.U, (f e g)⁻¹ * f e (g * n) ∈ L.U) →
        ∀ θ ∈ Bundle.fn A L.sub Q' A, φ e θ ∈ Bundle.fn A L'.sub Q' A := fun e L L' h θ hθ =>
      ⟨fun i hi g => by rw [eφ, hθ.1 i hi, mul_zero], fun i g n hn => by
        rw [eφ, eφ, ← hθ.2 i (F e g) ((F e g)⁻¹ * F e (g * n)) (h g n hn), mul_inv_cancel_left]⟩
    refine ⟨E, inferInstance, φ, fun e => ?_, fun L₁ a b c => ?_, fun θ hθ => ?_⟩
    · obtain ⟨_, ⟨L', a, rfl⟩, b, c⟩ := h1 e
      exact ⟨L', a, b, key e L L' c⟩
    · obtain ⟨_, ⟨L', a, rfl⟩, b, c, d⟩ := h2 _ ⟨L₁, a, rfl⟩ b c
      exact ⟨L', a, b, c, fun e => key e L₁ L' (d e)⟩
    classical
    have : ∀ i g, (p : A) ^ m ∣ θ i g - ∑ e, s e * θ i (F e g) := fun i g => by
      have := h3 A (fun g => if h : g ∈ D.K.toSubgroup then θ i ⟨g, h⟩ else 0) (fun g n hn => by
        have hK : n ∈ D.K.toSubgroup := L.le_K hn
        by_cases h : g ∈ D.K.toSubgroup
        · rw [dif_pos h, dif_pos (mul_mem h hK)]; exact hθ.2 i ⟨g, h⟩ ⟨n, hK⟩ hn
        · rw [dif_neg h, dif_neg (by rwa [mul_mem_cancel_right hK])]) g
      have hf : ∀ e, f e g ∈ D.K.toSubgroup := fun e => (F e g).2
      simpa only [dif_pos g.2, dif_pos (hf _)] using this
    choose η hη using this
    exact ⟨η, funext₂ fun i g => by simp [eφ, ← hη]⟩

end ArtinSoluble.R.Cube
